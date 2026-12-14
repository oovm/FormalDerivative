import FormalDerivativeCollatz.Shortcut

/-! 每个奇数步在 shortcut 时钟上恰占 a 次。若这个较细的时钟有
任何重复，则整个后续轨道有界，不能藏着一条互异的奇数子轨道。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem shortcut_even_run (a y : ℕ) : shortcut^[a] (2 ^ a * y) = y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply]
    simpa [shortcut] using ih

theorem shortcut_odd_run {x y a : ℕ} (ho : Odd x) (h : 2^a * y = 3*x+1)
    (hy : Odd y) : 0 < a ∧ shortcut^[a] x = y := by
  have hx := Nat.odd_iff.mp ho
  cases a with
  | zero =>
    have := Nat.odd_iff.mp hy
    simp only [pow_zero,one_mul] at h
    omega
  | succ a =>
    have hn : shortcut x = 2 ^ a * y := by
      rw [pow_succ',mul_assoc] at h
      simp [shortcut,hx,← h]
    exact ⟨by omega,by rw [iterate_succ_apply,hn,shortcut_even_run]⟩

theorem odd_clock_realization {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (r : ℕ) :
    shortcut^[∑ i ∈ range r, a i] (x 0) = x r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,add_comm,iterate_add_apply,ih]
    exact (shortcut_odd_run (ho r) (h r) (ho _)).2

theorem shortcut_repeat_bounded {n : ℕ}
    (h : ¬ Injective (fun k : ℕ => shortcut^[k] n)) :
    ∃ B, ∀ k : ℕ, shortcut^[k] n ≤ B := by
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  obtain ⟨i,j,hij,he⟩ : ∃ i j : ℕ, i < j ∧ shortcut^[i] n = shortcut^[j] n := by
    rcases lt_or_gt_of_ne hn with h'|h'
    · exact ⟨i,j,h',he⟩
    · exact ⟨j,i,h',he.symm⟩
  refine ⟨(range j).sup (fun k => shortcut^[k] n),fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < j
    · exact le_sup (f := fun t => shortcut^[t] n) (mem_range.mpr hk)
    · have eq : shortcut^[k] n = shortcut^[k-j+i] n := by
        rw [iterate_add_apply,he,← iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ k)]
      exact eq.trans_le (ih _ (by omega))

theorem odd_orbit_forces_injective {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    Injective (fun k : ℕ => shortcut^[k] (x 0)) := by
  by_contra hn
  obtain ⟨B,hB⟩ := shortcut_repeat_bounded hn
  have hs : (range (B+2)).image x ⊆ range (B+1) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [← odd_clock_realization h ho i]
    exact mem_range.mpr (Nat.lt_succ_of_le (hB _))
  have hc := card_le_card hs
  rw [card_image_of_injective _ hi,card_range,card_range] at hc
  omega

end FormalDerivativeCollatz
