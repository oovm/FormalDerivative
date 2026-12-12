import FormalDerivativeRiemann.DedekindFullFold

/-!
# 扣掉单位理想后的卷积保留每个带内零点的简单极点
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def properFold (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal.erase (n,1), primeDeviation K x.1 * normCount K x.2

theorem properFold_smaller {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ n.divisorsAntidiagonal.erase (n,1)) : x.1 < n ∧ 1 < x.2 := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hx
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
  have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => hn (by rw [← he, h, zero_mul])
  have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn (by rw [← he, h, mul_zero])
  have hne1 : x.2 ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    exact hne (Prod.ext he h)
  have ht : 1 < x.2 := by omega
  exact ⟨he ▸ (show x.1 < x.1 * x.2 from lt_mul_of_one_lt_right h1 ht),ht⟩

theorem properFold_sub {n : ℕ} (hn : n ≠ 0) :
    properFold K n = fullFold K n - primeDeviation K n := by
  have hm : (n,1) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hn⟩
  rw [eq_sub_iff_add_eq, properFold, fullFold, LSeries.convolution_def]
  simpa only [normCount_one, mul_one] using
    sum_erase_add _ (fun x : ℕ × ℕ => primeDeviation K x.1 * normCount K x.2) hm

theorem properFold_term (s : ℂ) (n : ℕ) :
    LSeries.term (properFold K) s n =
      LSeries.term (fullFold K) s n - LSeries.term (primeDeviation K) s n := by
  by_cases hn : n = 0
  · simp [hn]
  simp only [LSeries.term_of_ne_zero hn, properFold_sub K hn, sub_div]

noncomputable def properContinuation : ℂ → ℂ :=
  logDeriv (continuedZeta K) + (foldedContinuation K + riemannZeta)

theorem properFold_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (properFold K) s (properContinuation K s) := by
  have h := (fullFold_summable K hs).hasSum.sub (primeDeviation_summable K hs).hasSum
  have he : properContinuation K s =
      LSeries (fullFold K) s - LSeries (primeDeviation K) s := by
    rw [fullFold_series K hs, primeDeviation_series K hs, properContinuation, Pi.add_apply,
      Pi.add_apply]
    ring
  rw [he]
  exact h.congr_fun (fun n => properFold_term K s n)

theorem properContinuation_pole {ρ : ℂ} (hp : 0 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    meromorphicOrderAt (properContinuation K) ρ = -1 := by
  have hn : ρ ≠ 1 := by rintro rfl; simp at hlt
  have hr := (foldedContinuation_analytic K ρ ⟨hp,hn⟩).add (analyticOn_riemannZeta ρ hn)
  have hpole := continued_logDeriv_pole K hp hlt hz
  have hlt' : meromorphicOrderAt (logDeriv (continuedZeta K)) ρ <
      meromorphicOrderAt (foldedContinuation K + riemannZeta) ρ := by
    rw [hpole]
    exact lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hr.meromorphicOrderAt_nonneg
  exact (meromorphicOrderAt_add_eq_left_of_lt hr.meromorphicAt hlt').trans hpole

end FormalDerivativeRiemann.Dedekind
