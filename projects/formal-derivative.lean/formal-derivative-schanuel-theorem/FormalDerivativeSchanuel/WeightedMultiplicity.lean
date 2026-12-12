import FormalDerivativeSchanuel.WeightedWronskian
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Simultaneous nonvanishing at several weighted evaluation points
-/

noncomputable section

namespace FormalDerivativeSchanuel.WeightedWronskian

open Polynomial Matrix

variable {K : Type*} [Field K] {m : ℕ}
variable {w b : Fin m → K} {x : K} {p q : Fin m → K[X]} {u : ℕ}

def Vanish (w : Fin m → K) (x : K) (b : Fin m → K) (u : ℕ) (p : Fin m → K[X]) : Prop :=
  ∀ k < u, (∑ j, (((step w)^[k] p) j).eval x * b j) = 0

private theorem Vanish.lower (hp : Vanish w x b (u+1) p) : Vanish w x b u p :=
  fun k hk => hp k (by omega)

private theorem Vanish.next (hp : Vanish w x b (u+1) p) : Vanish w x b u (step w p) :=
  fun k hk => hp (k+1) (by omega)

private theorem iter_add (w : Fin m → K) (p q : Fin m → K[X]) (k : ℕ) :
    (step w)^[k] (p + q) = (step w)^[k] p + (step w)^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext j
    simp only [step, Pi.add_apply, map_add, mul_add]
    ring

private theorem Vanish.add (hp : Vanish w x b u p) (hq : Vanish w x b u q) :
    Vanish w x b u (p + q) := by
  intro k hk
  simp only [iter_add, Pi.add_apply, eval_add, add_mul, Finset.sum_add_distrib,
    hp k hk, hq k hk, add_zero]

private theorem Vanish.mul (hp : Vanish w x b u p) (f : K[X]) :
    Vanish w x b u (fun j => f * p j) := by
  induction u generalizing f p with
  | zero => intro k hk; omega
  | succ u ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Function.iterate_zero_apply, eval_mul, mul_assoc, ← Finset.mul_sum]
      have h := hp 0 (by omega)
      rw [show ∑ j, (p j).eval x * b j = 0 from h, mul_zero]
    | succ k =>
      have he : step w (fun j => f * p j) =
          (fun j => derivative f * p j) + (fun j => f * step w p j) := by
        funext j
        simp only [step, Pi.add_apply, derivative_mul]
        ring
      simp only [Function.iterate_succ_apply, he]
      exact ((ih hp.lower (derivative f)).add (ih hp.next f)) k (by omega)

private theorem vanish_sum {ι : Type*} (s : Finset ι) (P : ι → Fin m → K[X])
    (h : ∀ i, Vanish w x b u (P i)) : Vanish w x b u (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro k _
    have hz : step w 0 = 0 := by ext; simp [step]
    rw [Function.iterate_fixed hz k]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

private def col (i : Fin m) (f : K[X]) : Fin m → K[X] :=
  fun j => if i = j then f else 0

private theorem single_dvd [CharZero K] {i : Fin m} (hb : b i ≠ 0)
    {f : K[X]} (h : Vanish w x b u (col i f)) : (X - C x) ^ u ∣ f := by
  induction u generalizing f with
  | zero => simp
  | succ u ih =>
    have hr : f.IsRoot x := by
      have hz := h 0 (by omega)
      simp only [Function.iterate_zero_apply] at hz
      rw [Finset.sum_eq_single i] at hz
      · simp only [col, ite_true] at hz
        exact (mul_eq_zero.mp hz).resolve_right hb
      · intro j _ hji
        simp [col, Ne.symm hji]
      · simp
    have he : step w (col i f) = col i (derivative f + C (w i) * f) := by
      funext j
      by_cases hij : i = j
      · subst j; simp [step, col]
      · simp [step, col, hij]
    have hn := h.next
    rw [he] at hn
    have hd := dvd_sub (ih hn) (dvd_mul_of_dvd_right (ih h.lower) (C (w i)))
    rw [add_sub_cancel_right] at hd
    by_cases hf : f = 0
    · simp [hf]
    have hpos := (rootMultiplicity_pos hf).mpr hr
    have hder : derivative f ≠ 0 := by
      intro hh
      have hdg := derivative_eq_zero.mp hh
      have hle := natDegree_le_of_dvd (pow_rootMultiplicity_dvd f x) hf
      rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
      omega
    rw [← le_rootMultiplicity_iff hder, derivative_rootMultiplicity_of_root hr] at hd
    rw [← le_rootMultiplicity_iff hf]
    omega

/-- Each point consumes u degrees once the first m-1 rows are paid for. -/
theorem point_power_dvd [CharZero K] {i : Fin m} (hb : b i ≠ 0)
    (h : Vanish w x b (u + (m - 1)) p) :
    (X - C x) ^ u ∣ (wr w p).det := by
  let A := wr w p
  have rows (a : Fin m) : Vanish w x b u (A a) := by
    intro k hk
    have hh := h (k + a.val) (by omega)
    rw [Function.iterate_add_apply] at hh
    exact hh
  let P := fun (a j : Fin m) => A.adjugate i a * A a j
  have hs := vanish_sum Finset.univ P (fun a => (rows a).mul (A.adjugate i a))
  have he : (∑ a, P a) = col i A.det := by
    funext j
    rw [Finset.sum_apply]
    change (A.adjugate * A) i j = _
    rw [Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp [col, mul_ite]
  rw [he] at hs
  exact single_dvd hb hs

/-- If the total forced multiplicity exceeds the available degree, some
specific point and some derivative in the prescribed range must survive. -/
theorem exists_nonzero_observation [CharZero K] {l : ℕ}
    (hw : Function.Injective w) (hp : ∀ j, p j ≠ 0)
    {a : Fin l → K} (ha : Function.Injective a)
    {v : Fin l → Fin m → K} (hv : ∀ k, ∃ i, v k i ≠ 0)
    (hdeg : (∑ j, (p j).natDegree) < l * u) :
    ∃ k : Fin l, ∃ t < u + (m - 1),
      (∑ j, (((step w)^[t] p) j).eval (a k) * v k j) ≠ 0 := by
  by_contra! h
  have hd : (∏ k, (X - C (a k)) ^ u) ∣ (wr w p).det := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C ha hij).pow
    · intro k _
      obtain ⟨i, hi⟩ := hv k
      exact point_power_dvd hi (h k)
  have hle := (natDegree_le_of_dvd hd (det_ne_zero hw hp)).trans (degree_le w p)
  rw [natDegree_prod_of_monic _ _ (fun k _ => (monic_X_sub_C (a k)).pow u)] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hle
  exact hdeg.not_ge hle

end FormalDerivativeSchanuel.WeightedWronskian
