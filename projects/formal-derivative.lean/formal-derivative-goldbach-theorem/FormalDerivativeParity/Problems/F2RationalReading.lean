import FormalDerivativeParity.Problems.F2AdjacentCount
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# 二元域固定和上的有理函数值乘法导子

低端的读数张成有限的二元向量空间。扣去普通导数之后，可约高端的
固定和方程使它在乘 X 下封闭，因而只能为零。这里不假设一般加法性。
-/

namespace FormalDerivativeParity.F2Rational

open Polynomial F2Leading

noncomputable section

local notation "k" => ZMod 2
local notation "R" => (ZMod 2)[X]
local notation "K" => RatFunc (ZMod 2)
local notation "ι" => algebraMap R K

/-- No nonzero element of a finite binary space can have its whole X-orbit there. -/
private theorem stable_zero {I : Type} [Finite I] (f : I → K)
    (step : ∀ i, ι X * f i ∈ Submodule.span k (Set.range f)) (i : I) : f i = 0 := by
  let V := Submodule.span k (Set.range f)
  have : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range f)
  have : Finite V := Module.finite_of_finite k
  have stable (x : K) (hx : x ∈ V) : ι X * x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact step j
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add]; exact V.add_mem ihx ihy
    | smul a x _ ih => rw [mul_smul_comm]; exact V.smul_mem a ih
  have orbit (n : ℕ) : ι (X ^ n) * f i ∈ V := by
    induction n with
    | zero => simpa using (show f i ∈ V from Submodule.subset_span ⟨i, rfl⟩)
    | succ n ih => rw [pow_succ', map_mul, mul_assoc]; exact stable _ ih
  by_contra hn
  apply (Infinite.not_finite (α := ℕ))
  apply Finite.of_injective (fun n : ℕ => (⟨_, orbit n⟩ : V))
  intro a b e
  have eq : ι (X ^ a) * f i = ι (X ^ b) * f i := congrArg Subtype.val e
  have hp := IsFractionRing.injective R K (mul_right_cancel₀ hn eq)
  simpa using congrArg Polynomial.natDegree hp

/-- Read only the specified products and sums; unrecorded coordinates carry no data. -/
def residual (H : R) (m : ℕ) : Submodule K (R → K) where
  carrier := {D | D X = 0 ∧
    (∀ F, ¬ Recorded H m F → D F = 0) ∧
    (∀ A B : R, A.Monic → B.Monic → Recorded H m (A * B) →
      D (A * B) = ι A * D B + ι B * D A) ∧
    (∀ P : R, P.Monic → P.natDegree = m →
      (¬ Irreducible P ∨ ¬ Irreducible (H - P)) → D (H - P) = D H - D P)}
  zero_mem' := by refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro f g ⟨fx, fo, fm, fr⟩ ⟨gx, go, gm, gr⟩
    refine ⟨by simp [fx, gx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h, go F h]
    · intro A B a b d
      simp only [Pi.add_apply, fm A B a b d, gm A B a b d]; ring
    · intro P p d h
      simp only [Pi.add_apply, fr P p d h, gr P p d h]; ring
  smul_mem' := by
    rintro c f ⟨fx, fo, fm, fr⟩
    refine ⟨by simp [fx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h]
    · intro A B a b d
      simp [fm A B a b d]; ring
    · intro P p d h
      simp [fr P p d h, mul_sub]

variable {H : R} {m : ℕ} {D : R → K}

private theorem embed_ne {A : R} (ha : A.Monic) : ι A ≠ 0 :=
  fun e => ha.ne_zero (IsFractionRing.injective R K (e.trans (map_zero ι).symm))

private theorem powers (hw : D ∈ residual H m) (j : ℕ) (hj : j ≤ m) : D (X ^ j) = 0 := by
  obtain ⟨dx, _, prod, _⟩ := hw
  induction j with
  | zero =>
    have h := prod 1 1 monic_one monic_one (Or.inl ⟨monic_one.mul monic_one, by simp⟩)
    simpa using h
  | succ j ih =>
    rw [pow_succ, prod _ _ (monic_X_pow _) monic_X (Or.inl
      ⟨(monic_X_pow _).mul monic_X, by rw [← pow_succ, natDegree_X_pow]; omega⟩),
      dx, ih (by omega), mul_zero, mul_zero, add_zero]

/-- At the common factor X+1 the product and the fixed sum have the same two terms. -/
private theorem linear_zero (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) (hw : D ∈ residual H m)
    (a : k) : D (X + C a) = 0 := by
  obtain ⟨dx, _, prod, rel⟩ := hw
  rcases (show ∀ t : k, t = 0 ∨ t = 1 by decide) a with rfl | rfl
  · simpa using dx
  have root : X + C (1 : k) ∣ H := by
    rw [C_1]
    exact dvd_trans (dvd_mul_left _ _) ((admissible_iff_dvd H).mp ha)
  obtain ⟨U, hu⟩ := root
  have mu : U.Monic := (monic_X_add_C _).of_mul_monic_left (hu ▸ hH)
  have du : U.natDegree = m := by
    rw [hu, (monic_X_add_C _).natDegree_mul mu, natDegree_X_add_C] at dH
    omega
  have eq : H - U = X * U := by rw [hu, C_1]; ring
  have hr := rel U mu du (Or.inr (by
    rw [eq]; exact product_not_irred monic_X mu (by simp) (by omega)))
  have hu' := prod (X + C 1) U (monic_X_add_C _) mu (Or.inr (Or.inl hu.symm))
  rw [← hu, C_1, map_add, map_one] at hu'
  rw [eq, prod _ _ monic_X mu (Or.inr (Or.inr ⟨U, mu, du, eq.symm⟩)), dx,
      mul_zero, add_zero, hu'] at hr
  rw [C_1]
  apply (mul_eq_zero.mp (show ι U * D (X + 1) = 0 by linear_combination -hr)).resolve_left
  exact embed_ne mu

/-- Rigidity of all low values at the given target, without a degree bound on D. -/
theorem low_zero (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) (hw : D ∈ residual H m) :
    D H = 0 ∧ ∀ A : R, A.Monic → A.natDegree ≤ m → D A = 0 := by
  let I := {A : R // A.Monic ∧ A.natDegree = m}
  let f : I → K := fun A => D A.val
  let V := Submodule.span k (Set.range f)
  have row (A : I) : ∃ a : k, ∃ P : I, ι (X + C a) * f A = D H - f P := by
    obtain ⟨a, p, d⟩ := align hH dH A.property.1 A.property.2
    have eq := hw.2.2.2 _ p d (Or.inr (by
      rw [sub_sub_cancel]
      exact product_not_irred (monic_X_add_C _) A.property.1 (by simp)
        (by rw [A.property.2]; omega)))
    rw [sub_sub_cancel, hw.2.2.1 _ _ (monic_X_add_C _) A.property.1
      (Or.inr (Or.inr ⟨_, p, d, (sub_sub_cancel _ _).symm⟩)),
      linear_zero hH dH hm ha hw, mul_zero, add_zero] at eq
    exact ⟨a, ⟨_, p, d⟩, eq⟩
  have mem (A : I) : f A ∈ V := Submodule.subset_span ⟨A, rfl⟩
  obtain ⟨a, P, e⟩ := row ⟨X ^ m, monic_X_pow _, natDegree_X_pow _⟩
  change ι (X + C a) * D (X ^ m) = _ at e
  rw [powers hw _ le_rfl, mul_zero] at e
  have dh := sub_eq_zero.mp e.symm
  have on_top : ∀ A : I, f A = 0 := by
    apply stable_zero f
    intro A
    obtain ⟨b, B, hb⟩ := row A
    have h : ι (X + C b) * f A ∈ V := by
      rw [hb, dh]; exact V.sub_mem (mem P) (mem B)
    rcases (show ∀ t : k, t = 0 ∨ t = 1 by decide) b with rfl | rfl
    · simpa using h
    · rw [C_1, map_add, map_one, add_mul, one_mul] at h
      exact (V.add_mem_iff_left (mem A)).mp h
  refine ⟨dh.trans (on_top P), ?_⟩
  intro A ma da
  let j := m - A.natDegree
  have mx : (X ^ j * A).Monic := (monic_X_pow j).mul ma
  have deg : (X ^ j * A).natDegree = m := by
    rw [(monic_X_pow j).natDegree_mul ma, natDegree_X_pow]; unfold j; omega
  have eq : D (X ^ j * A) = 0 := on_top ⟨_, mx, deg⟩
  rw [hw.2.2.1 _ _ (monic_X_pow _) ma (Or.inl ⟨mx, deg.le⟩),
    powers hw _ (by unfold j; omega), mul_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (embed_ne (monic_X_pow _))

end

end FormalDerivativeParity.F2Rational
