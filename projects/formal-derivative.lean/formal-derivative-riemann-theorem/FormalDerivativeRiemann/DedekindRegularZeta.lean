import FormalDerivativeRiemann.DedekindComplexResidue

/-!
# 消去 ζ 在 1 处的简单极点，得到整个正实部半平面上的解析函数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def regularZeta (s : ℂ) : ℂ :=
  if s = 1 then (dedekindZeta_residue K : ℂ) else (s-1) * continuedZeta K s

theorem regularZeta_one : regularZeta K 1 = dedekindZeta_residue K := by simp [regularZeta]

theorem regularZeta_near {s : ℂ} (hne : s ≠ 1) :
    regularZeta K =ᶠ[𝓝 s] fun z => (z-1) * continuedZeta K z := by
  filter_upwards [eventually_ne_nhds hne] with z hz
  exact ite_eq_right hz

theorem regularZeta_analytic : AnalyticOnNhd ℂ (regularZeta K) {s : ℂ | 0 < s.re} := by
  intro s hs
  by_cases he : s = 1
  · subst s
    have h : (fun z : ℂ => (z-1) * continuedZeta K z) =ᶠ[𝓝[≠] 1] regularZeta K := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_right (show z ≠ 1 from hz)).symm
    have hm : MeromorphicAt (fun z : ℂ => (z-1) * continuedZeta K z) 1 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.mul (continuedZeta_meromorphic_one K)
    apply (hm.congr h).analyticAt
    rw [continuousAt_iff_punctured_nhds, regularZeta_one]
    exact (continuedZeta_residue K).congr' h
  exact ((analyticAt_id.sub analyticAt_const).mul
    (continuedZeta_analytic K s ⟨hs,he⟩)).congr (regularZeta_near K he).symm

theorem regularZeta_nonzero {s : ℂ} (hs : 1 ≤ s.re) : regularZeta K s ≠ 0 := by
  by_cases he : s = 1
  · rw [he, regularZeta_one]
    exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  rw [(regularZeta_near K he).eq_of_nhds]
  exact mul_ne_zero (sub_ne_zero.mpr he) (continuedZeta_ne_zero_of_one_le K hs he)

theorem continuedZeta_nonzero_near_one :
    ∀ᶠ s : ℂ in 𝓝[≠] 1, continuedZeta K s ≠ 0 := by
  have h := (regularZeta_analytic K 1 (by simp)).continuousAt.eventually
    (eventually_ne_nhds (regularZeta_nonzero K (s := 1) (by simp)))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with s hs hn
  rw [(regularZeta_near K (show s ≠ 1 from hn)).eq_of_nhds] at hs
  exact right_ne_zero_of_mul hs

theorem continuedZeta_simple_pole : meromorphicOrderAt (continuedZeta K) 1 = -1 := by
  have hm : MeromorphicAt (fun z : ℂ => z - 1) 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
    (hm.mul (continuedZeta_meromorphic_one K))).mp
    ⟨_, ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K), continuedZeta_residue K⟩
  rw [meromorphicOrderAt_mul hm (continuedZeta_meromorphic_one K),
    meromorphicOrderAt_id_sub_const] at ho
  cases he : meromorphicOrderAt (continuedZeta K) 1 with
  | top => simp [he] at ho
  | coe n =>
    rw [he] at ho
    have hh : (1:ℤ) + n = 0 := by exact_mod_cast ho
    subst_vars
    rw [show n = -1 by omega]
    rfl

end FormalDerivativeRiemann.Dedekind
