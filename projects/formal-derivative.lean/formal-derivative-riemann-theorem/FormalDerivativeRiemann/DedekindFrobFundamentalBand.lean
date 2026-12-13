import FormalDerivativeRiemann.DedekindFrobBufferedSum

/-! The same multiplicative section and its interior work for the whole band. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem lifted_multiplicative_section {P : Finset ℕ} {N q : ℕ} {ε : ℝ} {c : ℕ → ℝ}
    (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (f : ℕ → ℤ) {x : ℝ} (hx : 0 < x) :
    ∃! k : ℤ, Real.log (x * (q:ℝ)^k) ∈ liftedLogDomain N (Real.log q) c f := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp := zero_lt_one.trans hq'
  simpa only [Real.log_mul hx.ne' (zpow_pos hp _).ne',Real.log_zpow] using
    hc.fundamental (Real.log_pos hq') f (Real.log x)

theorem lifted_log_bounds {P : Finset ℕ} {N q n B : ℕ} {ε : ℝ} {c : ℕ → ℝ}
    (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (hB : B = q^n) {f : ℕ → ℤ} (hf : ∀ i, f i ∈ liftPeriods n) :
    liftedLogDomain N (Real.log q) c f ⊆ Set.Ico (-Real.log B) (Real.log B) := by
  rintro x ⟨i,hi,hl,hr⟩
  have hL := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have h0 := hc.cut_le hL (Nat.zero_le i) hi.le
  have h1 := hc.cut_le hL (show i+1 ≤ N from hi) le_rfl
  rw [hc.1] at h0
  rw [hc.2.1] at h1
  obtain ⟨ha,hb⟩ := mem_Ico.mp (hf i)
  have ha' : -(n:ℝ) ≤ f i := by exact_mod_cast ha
  have hb' : (f i:ℝ)+1 ≤ n := by exact_mod_cast (show f i+1 ≤ (n:ℤ) by omega)
  rw [hB,Nat.cast_pow,Real.log_pow]
  exact ⟨by linarith only [hl,h0,mul_le_mul_of_nonneg_right ha' hL.le],
    by linarith only [hr,h1,mul_le_mul_of_nonneg_right hb' hL.le]⟩

theorem trimmedPowerBand.realize {ω : ℕ → ℝ} {d q n B m : ℕ} {U : Finset ℝ} {w : ℝ}
    (h : trimmedPowerBand ω d q n B m U w) (hq : 1 < q) (hB : B = q^n) (hm : 0 < m) :
    ∃ D A : Set ℝ, D ⊆ Set.Ico (-Real.log B) (Real.log B) ∧
      (∀ x : ℝ, 0 < x → ∃! k : ℤ, Real.log (x * (q:ℝ)^k) ∈ D) ∧
      (∀ z ∈ A, ∀ u : ℝ, |u| < 1/(m:ℝ)^20 → z + u ∈ D) ∧
      ∀ s : ℝ, inLogBand U w s → Real.log q / d + (B:ℝ)/m <
        ∑ p ∈ (commonPrimeSample B m).filter
          (fun p : ℕ => Real.log p - logPrimeScale B m + Real.log s ∈ A), ω p := by
  obtain ⟨c,f,hc,hf,hs⟩ := h
  refine ⟨liftedLogDomain (m^4) (Real.log q) c f,
    bufferedLogCells (m^4) (Real.log q) (1/(m:ℝ)^20) c f,
    lifted_log_bounds hc hq hB hf,fun _ hx => lifted_multiplicative_section hc hq f hx,
    fun _ hz _ hu => bufferedLogCells.stable hz hu,?_⟩
  intro s hsu
  have hb := hs s hsu
  rw [lifted_prime_sum hc hq (by positivity) f ω (logPrimeScale B m) (Real.log s)] at hb
  exact hb

end FormalDerivativeRiemann.Dedekind
