import FormalDerivativeRiemann.DedekindSeriesBoundary

/-!
# 任意数域的理想计数、绝对收敛横坐标和形式导子
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

/-- 将范数不超过 n 的非零理想按精确范数分层。 -/
theorem normCount_partial (n : ℕ) :
    ∑ k ∈ Icc 1 n, ‖normCount K k‖ =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) := by
  classical
  have he : ∑ k ∈ Icc 1 n, ‖normCount K k‖ =
      ∑ k ∈ Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [normCount_apply K (Nat.ne_of_gt (mem_Icc.mp hk).1), Complex.norm_natCast]
  rw [he, ← Nat.cast_sum]
  congr 1
  symm
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem normCount_mean :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, ‖normCount K k‖) / (n : ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, normCount_partial, Nat.cast_le]

theorem normCount_summable_iff {s : ℂ} :
    LSeriesSummable (normCount K) s ↔ 1 < s.re := by
  refine ⟨fun h => lt_of_not_ge fun hs => normCount_not_summable K hs h, fun hs => ?_⟩
  refine LSeriesSummable_of_sum_norm_bigO ?_ zero_le_one hs
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using normCount_mean K)

theorem normCount_abscissa : LSeries.abscissaOfAbsConv (normCount K) = 1 := by
  apply le_antisymm
  · simpa using LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (f := normCount K) (x := 1) (fun y hy => (normCount_summable_iff K).2 hy)
  · by_contra! h
    have h' : LSeries.abscissaOfAbsConv (normCount K) < ((1 : ℂ).re : EReal) := by simpa
    exact normCount_not_summable K (s := 1) (by simp)
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re h')

/-- 每个理想贡献 log N(I)；同一范数下保留理想个数。 -/
noncomputable def normWeight : ArithmeticFunction ℂ :=
  FormalDerivative.convolutionDerivation (fun n => Complex.log n) (normCount K)

theorem normWeight_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normWeight K) s := by
  apply LSeriesSummable_logMul_of_lt_re (f := normCount K)
  rw [normCount_abscissa]
  exact_mod_cast hs

theorem dedekindZeta_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (dedekindZeta K) (-LSeries (normWeight K) s) s := by
  rw [← normCount_LSeries]
  apply LSeries_hasDerivAt
  rw [normCount_abscissa]
  exact_mod_cast hs

end FormalDerivativeRiemann.Dedekind
