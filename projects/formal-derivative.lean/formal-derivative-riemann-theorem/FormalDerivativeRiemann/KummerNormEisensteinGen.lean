import FormalDerivativeRiemann.KummerNormGen
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 平方自由 D 的一般 Kummer 范数非零（逻辑块 S64）

若 `P` 是 `D` 的单重不可约因子，则 `Y^m-D` 在 `P` 处 Eisenstein，
故在 `F[X][Y]` 中不可约。由 Gauss 引理，它在 `F(X)[Y]` 中仍不可约。
任何 `Y`-次数 `<m` 的非零 `u` 都不可能被它整除，于是在 PID `F(X)[Y]`
中互素，结式非零；再沿 `F[X]→F(X)` 的单射性得到 `F[X]` 中范数非零。

这给出一般 `m` 的关键非零判据，但还不是 Bombieri–Stepanov 的
辅助函数 `W≠0`：后者仍需把 `W` 表示为次数 `<m` 的非零 `u`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Ideal

variable {F : Type*} [Field F]

/-- `Y^m-D` 首一。 -/
theorem monic_kummerPolyY (m : ℕ) (hm : 0 < m) (D : F[X]) :
    (kummerPolyY m D).Monic :=
  Polynomial.monic_X_pow_sub_C D hm.ne'

/-- 单重素因子 `P` 给出 `Y^m-D` 的 Eisenstein 不可约性。 -/
theorem irreducible_kummerPolyY_of_prime_dvd_not_sq
    (m : ℕ) (hm : 0 < m) {D P : F[X]} (hP : Irreducible P)
    (hPD : P ∣ D) (hP2 : ¬ P * P ∣ D) :
    Irreducible (kummerPolyY m D) := by
  classical
  let 𝓟 : Ideal F[X] := Ideal.span {P}
  have hP0 : P ≠ 0 := hP.ne_zero
  have hprime : 𝓟.IsPrime := by
    dsimp only [𝓟]
    rw [Ideal.span_singleton_prime hP0]
    exact irreducible_iff_prime.mp hP
  have hne_top : 𝓟 ≠ ⊤ := by
    dsimp only [𝓟]
    exact Ideal.span_singleton_ne_top hP.not_isUnit
  have hmonic := monic_kummerPolyY m hm D
  have hmem : ∀ {n : ℕ}, n < (kummerPolyY m D).natDegree →
      (kummerPolyY m D).coeff n ∈ 𝓟 := by
    intro n hn
    rw [natDegree_kummerPolyY m hm D] at hn
    by_cases hn0 : n = 0
    · subst n
      have hcoeff : (kummerPolyY m D).coeff 0 = -D := by
        rw [kummerPolyY, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C]
        simp
      rw [hcoeff, Ideal.mem_span_singleton]
      exact dvd_neg.mpr hPD
    · have hcoeff : (kummerPolyY m D).coeff n = 0 := by
        rw [kummerPolyY, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C]
        simp [hn0]
      rw [hcoeff]
      exact Ideal.zero_mem _
  have hnotMem : (kummerPolyY m D).coeff 0 ∉ 𝓟 ^ 2 := by
    have hcoeff : (kummerPolyY m D).coeff 0 = -D := by
      rw [kummerPolyY, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C]
      simp
    rw [hcoeff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    apply hP2
    have h' : P ^ 2 ∣ -D := by simpa using h
    have h'' : P * P ∣ -D := by simpa [pow_two] using h'
    exact dvd_neg.mp h''
  have hE : (kummerPolyY m D).IsEisensteinAt 𝓟 :=
    hmonic.isEisensteinAt_of_mem_of_notMem hne_top hmem hnotMem
  have hdeg : (kummerPolyY m D).natDegree = m := natDegree_kummerPolyY m hm D
  exact hE.irreducible hprime hmonic.isPrimitive (hdeg.symm ▸ hm)

/-- **次数 `<m` 的非零 `u` 有非零结式范数**（`D` 有单重不可约因子）。 -/
theorem normM_ne_zero_of_natDegree_lt
    (m : ℕ) (hm : 0 < m) {D P : F[X]} (hP : Irreducible P)
    (hPD : P ∣ D) (hP2 : ¬ P * P ∣ D)
    {u : Polynomial (F[X])} (hu0 : u ≠ 0) (hu : u.natDegree < m) :
    normM m D u ≠ 0 := by
  classical
  let R := F[X]
  let K := FractionRing R
  let f : Polynomial R := kummerPolyY m D
  have hfIrr : Irreducible f := irreducible_kummerPolyY_of_prime_dvd_not_sq m hm hP hPD hP2
  have hmonic : f.Monic := monic_kummerPolyY m hm D
  have hfKIrr : Irreducible (f.map (algebraMap R K)) :=
    (hmonic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hfIrr
  have hmap_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have huK0 : u.map (algebraMap R K) ≠ 0 := by
    intro h
    exact hu0 (Polynomial.map_injective _ hmap_inj h)
  have huKdeg : (u.map (algebraMap R K)).natDegree = u.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hmap_inj u
  have hfKdeg : (f.map (algebraMap R K)).natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective hmap_inj,
      natDegree_kummerPolyY m hm D]
  have hcop : IsCoprime (f.map (algebraMap R K)) (u.map (algebraMap R K)) := by
    rw [hfKIrr.coprime_iff_not_dvd]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd huK0
    rw [hfKdeg, huKdeg] at hle
    omega
  have hresK : resultant (f.map (algebraMap R K)) (u.map (algebraMap R K))
      m u.natDegree ≠ 0 := by
    have h := resultant_ne_zero (f.map (algebraMap R K)) (u.map (algebraMap R K)) hcop
    rwa [hfKdeg, huKdeg] at h
  have hmapres := resultant_map_map (φ := algebraMap R K) (f := f) (g := u)
    (m := m) (n := u.natDegree)
  intro hzero
  apply hresK
  calc
    (f.map (algebraMap R K)).resultant (u.map (algebraMap R K)) m u.natDegree
        = algebraMap R K (f.resultant u m u.natDegree) := hmapres
    _ = algebraMap R K (normM m D u) := rfl
    _ = 0 := by rw [hzero, map_zero]

/-- 平方自由且非常数 `D` 的一般范数非零判据。 -/
theorem normM_ne_zero_of_squarefree
    (m : ℕ) (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hDunit : ¬ IsUnit D)
    (hsf : Squarefree D) {u : Polynomial (F[X])}
    (hu0 : u ≠ 0) (hu : u.natDegree < m) : normM m D u ≠ 0 := by
  classical
  obtain ⟨P, hPirr, hPD⟩ := WfDvdMonoid.exists_irreducible_factor hDunit hD0
  have hP2 : ¬ P * P ∣ D := by
    have h := (squarefree_iff_no_irreducibles hD0).mp hsf P hPirr
    exact h
  exact normM_ne_zero_of_natDegree_lt m hm hPirr hPD hP2 hu0 hu

end Kummer
end FormalDerivativeRiemann
