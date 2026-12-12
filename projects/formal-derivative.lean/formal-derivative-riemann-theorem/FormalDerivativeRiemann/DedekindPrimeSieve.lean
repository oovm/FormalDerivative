import Mathlib.Analysis.Normed.Group.Tannery
import FormalDerivativeRiemann.DedekindIdealSeries

/-!
# 从有限素理想筛直接推出 Dedekind ζ 的非消失
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open scoped Classical

abbrev PrimeIdeal := {P : Ideal (𝓞 K) // Prime P}

noncomputable def sift (s : ℂ) (S : Finset (PrimeIdeal K)) (J : Ideal (𝓞 K)) : ℂ :=
  if ∀ P ∈ S, ¬ P.val ∣ J then idealTerm K s J else 0

theorem norm_sift_le (s : ℂ) (S : Finset (PrimeIdeal K)) (J : Ideal (𝓞 K)) :
    ‖sift K s S J‖ ≤ ‖idealTerm K s J‖ := by
  unfold sift
  split <;> simp

theorem sift_summable {s : ℂ} (hs : 1 < s.re) (S : Finset (PrimeIdeal K)) :
    Summable (sift K s S) :=
  (idealTerm_summable K hs).norm.of_norm_bounded (norm_sift_le K s S)

theorem sift_mul {S : Finset (PrimeIdeal K)} {P : PrimeIdeal K} (hP : P ∉ S)
    (s : ℂ) (J : Ideal (𝓞 K)) :
    sift K s S (P.val*J) = idealTerm K s P.val * sift K s S J := by
  have he : (∀ Q ∈ S, ¬ Q.val ∣ P.val*J) ↔ ∀ Q ∈ S, ¬ Q.val ∣ J := by
    constructor
    · exact fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd _)
    · intro h Q hQ hd
      rcases Q.property.dvd_or_dvd hd with hd' | hd'
      · have hq : Q = P := Subtype.ext ((prime_dvd_prime_iff_eq Q.property P.property).mp hd')
        exact hP (hq ▸ hQ)
      exact h Q hQ hd'
  simp only [sift, he, idealTerm_mul, mul_ite, mul_zero]

/-- 被删去的项恰为 P 的倍数；乘 P 单射，且不改变旧筛条件。 -/
theorem sift_insert {s : ℂ} (hs : 1 < s.re) {S : Finset (PrimeIdeal K)}
    {P : PrimeIdeal K} (hP : P ∉ S) :
    (∑' J, sift K s (insert P S) J) =
      (1 - idealTerm K s P.val) * ∑' J, sift K s S J := by
  let f := fun J => sift K s S J - sift K s (insert P S) J
  have hi : Function.Injective (fun J => P.val*J) := fun _ _ he => mul_left_cancel₀ P.property.ne_zero he
  have hr : Function.support f ⊆ Set.range (fun J => P.val*J) := by
    intro J hj
    by_contra h
    have hn : ¬ P.val ∣ J := fun ⟨A, hA⟩ => h ⟨A, hA.symm⟩
    exact hj (by simp [f, sift, hn])
  have hm : ∀ J, f (P.val*J) = idealTerm K s P.val * sift K s S J := by
    intro J
    have hz : sift K s (insert P S) (P.val*J) = 0 := by
      apply ite_eq_right
      exact fun h => h P (mem_insert_self _ _) (dvd_mul_right _ _)
    simp only [f, hz, sub_zero, sift_mul K hP]
  have he := hi.tsum_eq hr
  simp only [hm, tsum_mul_left] at he
  change _ = ∑' J, (sift K s S J - sift K s (insert P S) J) at he
  rw [(sift_summable K hs S).tsum_sub (sift_summable K hs (insert P S))] at he
  linear_combination he

theorem sift_tsum {s : ℂ} (hs : 1 < s.re) (S : Finset (PrimeIdeal K)) :
    (∑' J, sift K s S J) = (∏ P ∈ S, (1 - idealTerm K s P.val)) * dedekindZeta K s := by
  induction S using Finset.induction_on with
  | empty => simp [sift, dedekindZeta_eq_tsum_ideal K hs]
  | @insert P S hP ih => rw [sift_insert K hs hP, ih, prod_insert hP, mul_assoc]

/-- 每个非零非单位理想最终都被筛掉；单位理想始终留下。 -/
theorem sift_tendsto (s : ℂ) (J : Ideal (𝓞 K)) :
    Tendsto (fun S => sift K s S J) atTop (𝓝 (if J = 1 then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h1 : J = 1
  · subst J
    refine Eventually.of_forall fun S => ?_
    have h : ∀ P ∈ S, ¬ (P : PrimeIdeal K).val ∣ 1 :=
      fun P _ hd => P.property.not_isUnit (isUnit_of_dvd_one hd)
    simp only [sift, ite_true, idealTerm_one]
    exact (ite_eq_left h).symm
  by_cases h0 : J = 0
  · subst J
    exact Eventually.of_forall fun S => by simp only [sift, h1, ite_false, idealTerm_zero, ite_self]
  have hu : ¬ IsUnit J := fun h => h1 (by simpa using (Ideal.isUnit_iff.mp h))
  obtain ⟨P, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  let p : PrimeIdeal K := ⟨P, hp.prime⟩
  filter_upwards [eventually_ge_atTop ({p} : Finset (PrimeIdeal K))] with S hS
  have hn : ¬ ∀ Q ∈ S, ¬ Q.val ∣ J := fun h => h p (hS (mem_singleton_self _)) hd
  simp only [sift, hn, h1, ite_false]

theorem sift_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S => (∏ P ∈ S, (1 - idealTerm K s (P : PrimeIdeal K).val)) *
      dedekindZeta K s) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := sift K s) (g := fun J => if J = 1 then (1 : ℂ) else 0)
    (idealTerm_summable K hs).norm (sift_tendsto K s)
    (Eventually.of_forall (norm_sift_le K s))
  have he : (∑' J : Ideal (𝓞 K), if J = 1 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single 1 (fun J hJ => ite_eq_right hJ), ite_eq_left rfl]
  simpa only [sift_tsum K hs, he] using h

theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  intro hz
  have h := sift_limit K hs
  simp only [hz, mul_zero] at h
  exact one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

theorem inverse_euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : PrimeIdeal K => 1 - idealTerm K s P.val) (dedekindZeta K s)⁻¹ := by
  have h := (sift_limit K hs).div_const (dedekindZeta K s)
  change Tendsto (fun S : Finset (PrimeIdeal K) =>
    ∏ P ∈ S, (1 - idealTerm K s P.val)) atTop (𝓝 (dedekindZeta K s)⁻¹)
  simpa only [mul_div_cancel_right₀ _ (dedekindZeta_ne_zero K hs), one_div] using h

theorem normWeight_div_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (normWeight K) s / dedekindZeta K s = -logDeriv (dedekindZeta K) s := by
  rw [logDeriv_apply, (dedekindZeta_hasDerivAt K hs).deriv, neg_div, neg_neg]

end FormalDerivativeRiemann.Dedekind
