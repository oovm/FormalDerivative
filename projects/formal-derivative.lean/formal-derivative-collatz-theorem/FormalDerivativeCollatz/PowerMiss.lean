import FormalDerivativeCollatz.ParityTilt
import FormalDerivativeCollatz.OrdinaryResidue

/-! A deterministic threshold for the actual integer after k shortcut
ticks, including every additive correction. -/

namespace FormalDerivativeCollatz

open Finset Real Function
set_option autoImplicit false
set_option maxHeartbeats 900000

def PowerMiss (θ : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ j : ℕ, (n:ℝ)^θ < (ordinary^[j] n:ℝ)

noncomputable def powerMisses (P : ℕ → Prop) (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => P n ∧ PowerMiss θ n

theorem power_gap {θ : ℝ} (hθ : log 3/log 4 < θ) :
    0 < θ ∧ ∃ t : ℝ, 0 < t ∧ ∃ K : ℕ, ∀ k ≥ K,
      log 2 + ((1+t)*k/2)*log 3 ≤ θ*(k*(log 2-t)) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ := log_pos (by norm_num : (1:ℝ) < 3)
  have h₄ := log_pos (by norm_num : (1:ℝ) < 4)
  have hp := (div_pos h₃ h₄).trans hθ
  have hgap := (div_lt_iff₀ h₄).mp hθ
  rw [show log 4 = 2*log 2 by rw [show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]; ring] at hgap
  let t := (θ*log 2-log 3/2)/(2*θ+log 3)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have he : t*(2*θ+log 3) = θ*log 2-log 3/2 :=
    div_mul_cancel₀ _ (by positivity)
  have hs : 0 < θ*(log 2-t)-(1+t)/2*log 3 := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (log 2/(θ*(log 2-t)-(1+t)/2*log 3))
  refine ⟨hp,t,ht,K,fun k hk => ?_⟩
  have hb := (div_lt_iff₀ hs).mp (hK.trans_le (by exact_mod_cast hk : (K:ℝ) ≤ k))
  linarith

theorem endpoint_power_bound {n k : ℕ} {t θ : ℝ} (hθ : 0 < θ)
    (hk : log 2 + ((1+t)*k/2)*log 3 ≤ θ*(k*(log 2-t)))
    (hn : n < 2^k) (hl : (2:ℝ)^k * exp (-t)^k ≤ n)
    (ho : 2*(oddSteps k n:ℝ)-k ≤ t*k) :
    (shortcut^[k] n:ℝ) < (n:ℝ)^θ := by
  have h₃ := log_pos (by norm_num : (1:ℝ) < 3)
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hu : shortcut^[k] n < 2*3^oddSteps k n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    refine (shortcut_affine_upper _ _).trans_le ?_
    calc
      _ ≤ 3^oddSteps k n*(2^k+2^k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine lt_of_lt_of_le (b := 2*(3:ℝ)^oddSteps k n) (by exact_mod_cast hu) ?_
  have hh := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at hh
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hn',
    log_mul (by norm_num) (by positivity),log_pow]
  linarith only [hk,mul_le_mul_of_nonneg_right ho h₃.le,mul_le_mul_of_nonneg_left hh hθ.le]

theorem power_miss_tail {θ : ℝ} (hθ : log 3/log 4 < θ) :
    ∃ t : ℝ, 0 < t ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ n < 2^k, PowerMiss θ n →
      (n:ℝ) < (2:ℝ)^k * exp (-t)^k ∨ t*k ≤ 2*(oddSteps k n:ℝ)-k := by
  obtain ⟨hp,t,ht,K,hK⟩ := power_gap hθ
  refine ⟨t,ht,K,fun k hk n hn hm => ?_⟩
  by_contra! hh
  have he := hm.2 (k+oddSteps k n)
  rw [(shortcut_ordinary_counts n k).1] at he
  exact he.not_ge (endpoint_power_bound hp (hK k hk) hn hh.1 hh.2.le).le

theorem power_miss_bound {θ : ℝ} (hθ : log 3/log 4 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ N ≤ 2^k, ∀ P : ℕ → Prop,
      ((powerMisses P θ N).card:ℝ) ≤ 2*(2:ℝ)^k*ρ^k := by
  classical
  obtain ⟨t,ht,K,hK⟩ := power_miss_tail hθ
  let ρ := max (exp (-t)) (exp (-(t^2)/2))
  have hρ : ρ < 1 := max_lt (exp_lt_one_iff.mpr (by linarith))
    (exp_lt_one_iff.mpr (by nlinarith))
  refine ⟨ρ,lt_of_lt_of_le (exp_pos _) (le_max_left _ _),hρ,K,fun k hk N hN P => ?_⟩
  let S := powerMisses P θ N
  let U := S.filter fun n => t*k ≤ 2*(oddSteps k n:ℝ)-k
  have hs : S ⊆ range (2^k) := (filter_subset _ _).trans (range_mono hN)
  have hu := parity_upper_tail ht (s := U) ((filter_subset _ _).trans hs)
    (fun _ hn => (mem_filter.mp hn).2)
  let R := (2:ℝ)^k*exp (-t)^k
  have hsmall : ((S \ U).card:ℝ) ≤ R := by
    have hb : (S \ U).card ≤ (range ⌊R⌋₊).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n-1)
      · intro n hn
        obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
        have hm : PowerMiss θ n := (mem_filter.mp
          (show n ∈ (range N).filter (fun n => P n ∧ PowerMiss θ n) from hn)).2.2
        have hl : (n:ℝ) < R := (hK k hk n (mem_range.mp (hs hn)) hm).resolve_right
          (fun h => hn' (mem_filter.mpr ⟨hn,h⟩))
        have := Nat.le_floor hl.le
        have := hm.1
        exact mem_range.mpr (show n-1 < ⌊R⌋₊ by omega)
      · intro n hn m hm he
        have hp (v : ℕ) (hv : v ∈ S \ U) : 0 < v := (mem_filter.mp
          (show v ∈ (range N).filter (fun v => P v ∧ PowerMiss θ v) from
            (mem_sdiff.mp hv).1)).2.2.1
        have := hp n hn
        have := hp m hm
        dsimp only at he
        omega
    rw [card_range] at hb
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by unfold R; positivity))
  have hsum : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show U ⊆ S from filter_subset _ _)
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (show exp (-t) ≤ ρ from le_max_left _ _) k)
    (by positivity : (0:ℝ) ≤ 2^k)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (show exp (-(t^2)/2) ≤ ρ from le_max_right _ _) k)
    (by positivity : (0:ℝ) ≤ 2^k)
  change (S.card:ℝ) ≤ _
  linarith only [hsum,hsmall.trans h₁,hu.trans h₂]

end FormalDerivativeCollatz
