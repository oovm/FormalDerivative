import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A nonvanishing Hermite witness at prescribed nodes

With R the monic polynomial of the distinct nodes, take the formal
antiderivative sums of R^N X^i.  Vanishing of every observation would
give an extra order at every node, beyond the degree bound.
-/

noncomputable section

namespace FormalDerivativeSchanuel.HermiteWitness

open Polynomial Matrix

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- At a zero of H, divisibility of H - H' gains one order for H. -/
theorem gain_order {a : K} {H : K[X]} {N : ℕ} (hz : H.eval a = 0)
    (hd : (X - C a) ^ N ∣ H - derivative H) :
    (X - C a) ^ (N + 1) ∣ H := by
  by_cases h : H = 0
  · simp [h]
  have hr : H.IsRoot a := hz
  have hpos := (rootMultiplicity_pos h).mpr hr
  have hder : derivative H ≠ 0 := by
    intro he
    have hdeg := derivative_eq_zero.mp he
    have hle := natDegree_le_of_dvd (pow_rootMultiplicity_dvd H a) h
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
    omega
  rw [← le_rootMultiplicity_iff h]
  by_contra! hlt
  have hpow : (X - C a) ^ rootMultiplicity a H ∣ H - derivative H :=
    dvd_trans (pow_dvd_pow _ (by omega)) hd
  have hdiv := dvd_sub (pow_rootMultiplicity_dvd H a) hpow
  rw [sub_sub_cancel, ← le_rootMultiplicity_iff hder,
    derivative_rootMultiplicity_of_root hr] at hdiv
  omega

variable (z : Fin m → K) (N : ℕ)

def nodes : K[X] := ∏ j, (X - C (z j))

omit [CharZero K] in
private theorem nodes_degree : (nodes z).natDegree = m := by
  unfold nodes
  rw [natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp

/-- The evaluation map has trivial kernel on all multipliers of degree below m. -/
theorem multiplier_eq_zero (hinj : Function.Injective z) {Q : K[X]}
    (hdeg : Q.natDegree < m)
    (hz : ∀ j, (sumIDeriv (nodes z ^ N * Q)).eval (z j) = 0) : Q = 0 := by
  let H := sumIDeriv (nodes z ^ N * Q)
  have he : H - derivative H = nodes z ^ N * Q := by
    exact sub_eq_of_eq_add (sumIDeriv_eq_self_add _)
  have hdiv : nodes z ^ (N + 1) ∣ H := by
    unfold nodes
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C hinj hij).pow
    · intro j hj
      apply gain_order (hz j)
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem
        (fun i => X - C (z i)) hj) _) _
  by_contra hq
  have hn : nodes z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hh : H ≠ 0 := by
    intro hc
    rw [hc, map_zero, sub_zero] at he
    exact mul_ne_zero (pow_ne_zero _ hn) hq he.symm
  have hle := natDegree_le_of_dvd hdiv hh
  rw [natDegree_pow, nodes_degree, Nat.succ_mul] at hle
  have hpos : H.natDegree ≠ 0 := by omega
  have hs := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt (natDegree_derivative_lt hpos),
    natDegree_mul (pow_ne_zero N hn) hq, natDegree_pow, nodes_degree] at hs
  omega

def observations : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun j i => (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j)

private theorem kernel_eq_zero (hinj : Function.Injective z) (v : Fin m → K)
    (hv : observations z N *ᵥ v = 0) : v = 0 := by
  by_cases hm : m = 0
  · subst m
    exact Subsingleton.elim _ _
  let Q : K[X] := ∑ i : Fin m, C (v i) * X ^ i.val
  have hdeg : Q.natDegree < m := by
    apply Nat.lt_of_le_of_lt _ (show m - 1 < m by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_pow, natDegree_X, mul_one, zero_add]
    omega
  have he : Q = 0 := by
    apply multiplier_eq_zero z N hinj hdeg
    intro j
    have hj := congrFun hv j
    change (∑ i : Fin m, (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j) * v i) = 0 at hj
    unfold Q
    rw [Finset.mul_sum, map_sum, eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hj
    rw [mul_left_comm, ← Polynomial.smul_eq_C_mul, map_smul,
      Polynomial.smul_eq_C_mul, eval_mul, eval_C, mul_comm]
  funext i
  have hc := congrArg (fun p : K[X] => p.coeff i.val) he
  simpa [Q, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hc

/-- Invertibility needs only distinct nodes, in any characteristic-zero field. -/
theorem observations_isUnit (hinj : Function.Injective z) : IsUnit (observations z N) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  apply sub_eq_zero.mp
  apply kernel_eq_zero z N hinj
  rw [Matrix.mulVec_sub, h, sub_self]

/-- A fixed nonzero coefficient vector survives at least one of the m tests. -/
theorem exists_nonzero (hinj : Function.Injective z) {b : Fin m → K} (hb : b ≠ 0) :
    ∃ i : Fin m, ∑ j : Fin m, b j *
      (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j) ≠ 0 := by
  by_contra! h
  apply hb
  apply (Matrix.vecMul_injective_iff_isUnit.mpr (observations_isUnit z N hinj))
  change b ᵥ* observations z N = (0 : Fin m → K) ᵥ* observations z N
  rw [Matrix.zero_vecMul]
  funext i
  exact h i

variable {R : Type*} [CommRing R] [Algebra R K]

omit [CharZero K] in
private theorem clear_eval (d u : R) (x : K) (hx : algebraMap R K d * x = algebraMap R K u)
    {L : ℕ} {P : R[X]} (hP : P.natDegree ≤ L) :
    ∃ a : R, algebraMap R K d ^ L * aeval x P = algebraMap R K a := by
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * d ^ (L - j) * u ^ j, ?_⟩
  rw [aeval_def, eval₂_eq_sum_range, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j ≤ L := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hP
  rw [map_mul, map_mul, map_pow, map_pow, ← hx, mul_pow]
  nth_rw 1 [← Nat.sub_add_cancel hjL]
  rw [pow_add]
  ring

/-- Clear denominators at arbitrary nodes. The witness is a nonzero multiple
of N! in the coefficient ring, with an explicit exponent on the denominator. -/
theorem exists_factorial_witness [Nontrivial R] (hinj : Function.Injective z)
    (d : R) (hd : algebraMap R K d ≠ 0)
    (u b : Fin m → R) (hu : ∀ j, algebraMap R K d * z j = algebraMap R K (u j))
    (hb : (fun j => algebraMap R K (b j)) ≠ 0) :
    ∃ (i : Fin m) (a : R), algebraMap R K a ≠ 0 ∧
      algebraMap R K d ^ (m * N + (N * m + i.val)) *
        (∑ j : Fin m, algebraMap R K (b j) *
          (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j)) =
        (N.factorial : K) * algebraMap R K a := by
  obtain ⟨i, hi⟩ := exists_nonzero z N hinj hb
  let D := algebraMap R K d
  let M : R[X] := ∏ j, (C d * X - C (u j))
  let P := M ^ N * X ^ i.val
  have hM : M.map (algebraMap R K) = C (D ^ m) * nodes z := by
    unfold M nodes
    rw [Polynomial.map_prod]
    have hterm (j : Fin m) : (C d * X - C (u j)).map (algebraMap R K) =
        C D * (X - C (z j)) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, ← hu j,
        map_mul, mul_sub]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_pow]
  have hP : P.map (algebraMap R K) = C (D ^ (m * N)) * (nodes z ^ N * X ^ i.val) := by
    unfold P
    rw [Polynomial.map_mul, Polynomial.map_pow, hM, Polynomial.map_pow, map_X, mul_pow,
      pow_mul, mul_assoc]
    simp only [map_pow]
  have hdeg : P.natDegree ≤ N * m + i.val := by
    have hmd : M.natDegree ≤ m := by
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin m, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro j _
          exact (natDegree_sub_le _ _).trans (max_le
            ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
        _ = m := by simp
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    exact Nat.add_le_add_right (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hmd)) _
  obtain ⟨g, hg, heval⟩ := aeval_sumIDeriv K P N
  have hc (j : Fin m) := clear_eval d (u j) (z j) (hu j)
    (hg.trans ((Nat.sub_le _ _).trans hdeg))
  choose a ha using hc
  have hval (j : Fin m) :
      D ^ (m * N + (N * m + i.val)) *
        (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j) =
        (N.factorial : K) * algebraMap R K (a j) := by
    have hdiv : (X - C (z j)) ^ N ∣ P.map (algebraMap R K) := by
      rw [hP]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
        (Finset.dvd_prod_of_mem (fun k => X - C (z k)) (Finset.mem_univ j)) _) _) _
    have he := heval _ hdiv
    rw [aeval_sumIDeriv_eq_eval, hP, ← Polynomial.smul_eq_C_mul, map_smul, eval_smul,
      smul_eq_mul, nsmul_eq_mul] at he
    rw [pow_add, mul_comm (D ^ (m * N)), mul_assoc, he, ← ha j]
    unfold D
    ring
  let w := ∑ j, b j * a j
  have hw : D ^ (m * N + (N * m + i.val)) *
      (∑ j, algebraMap R K (b j) * (sumIDeriv (nodes z ^ N * X ^ i.val)).eval (z j)) =
      (N.factorial : K) * algebraMap R K w := by
    unfold w
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, hval, map_mul, mul_left_comm]
  refine ⟨i, w, ?_, hw⟩
  intro hw0
  rw [hw0, mul_zero] at hw
  exact mul_ne_zero (pow_ne_zero _ hd) hi hw

end FormalDerivativeSchanuel.HermiteWitness
