import FormalDerivativeCollatz.CoupledTernaryFlexible

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 出口是连续访问的最后一项走偶步之后的整数。 -/
def SectionExit (y : ℕ) : Prop := FlexibleSection (2*y)

theorem SectionExit.spec {y : ℕ} (h : SectionExit y) :
    1 < y ∧ y%3 = 1 ∧ ¬FlexibleSection y := by
  have ha := FlexibleSection.gt_two h
  have hb := FlexibleSection.mod_three h
  exact ⟨by omega,by omega,fun hy => by have := hy.mod_three; omega⟩

theorem FlexibleSection.reaches_exit {z : ℕ} (h : FlexibleSection z) :
    ∃ t : ℕ, (∀ j ≤ t, FlexibleSection (shortcut^[j] z)) ∧
      SectionExit (shortcut^[t+1] z) := by
  classical
  have hex : ∃ k : ℕ, ¬ 2^k ∣ z+1 := by
    exact ⟨z+1, fun hd => Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd (by omega) hd)⟩
  have hn := Nat.find_spec hex
  obtain ⟨t,ht⟩ : ∃ t, Nat.find hex = t+1 := by
    cases he : Nat.find hex with
    | zero => simp [he] at hn
    | succ k => exact ⟨k,rfl⟩
  rw [ht] at hn
  have hv := (h.run_iff t).mpr (not_not.mp (Nat.find_min hex (show t < Nat.find hex by omega)))
  have hu := hv t le_rfl
  have ho : shortcut^[t] z % 2 ≠ 1 := by
    intro hi
    apply hn
    apply (h.run_iff _).mp
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · rw [iterate_succ_apply']
      exact hu.next_iff.mpr hi
    exact hv _ (by omega)
  have he := twice_shortcut (shortcut^[t] z)
  rw [show shortcut^[t] z % 2 = 0 by omega, pow_zero, one_mul, add_zero] at he
  refine ⟨t,hv,?_⟩
  rwa [SectionExit,iterate_succ_apply',he]

/-- 每个未归起点的任意尾部都再次到达出口；所取时刻严格晚于该尾部起点。 -/
theorem miss_late_exit {x : ℕ} (hx : 0 < x) (hn : ¬HitsOne x) (B : ℕ) :
    ∃ t > B, SectionExit (shortcut^[t] x) := by
  classical
  let z := shortcut^[B] x
  have hp : 0 < z := shortcut_pos_iterate hx B
  have hm : ¬HitsOne z := fun h => hn ((hits_shortcut x B).mpr h)
  have he : ∃ i, FastSection (shortcut^[i] z) := by
    by_contra! hh
    apply (hitsOne_iff_sectionTimes_bounded hp).mpr.mt hm
    refine ⟨0,fun n => ?_⟩
    simp [sectionTimes,hh]
  obtain ⟨i,hi⟩ := he
  obtain ⟨k,_,hk⟩ := hi.flexible.reaches_exit
  refine ⟨k+1+(i+B),by omega,?_⟩
  rw [iterate_add_apply,iterate_add_apply shortcut i B x]
  exact hk

/-- 只须在出口集合上证明某次下降。下降目标可为一，也可为更小的出口。 -/
theorem integerCollatz_iff_exit_descent :
    IntegerCollatz ↔ ∀ y, SectionExit y → ∃ k, shortcut^[k] y < y ∧
      (shortcut^[k] y = 1 ∨ SectionExit (shortcut^[k] y)) := by
  classical
  constructor
  · intro h y hy
    have hp := hy.spec.1
    have hh := h y (by omega)
    obtain ⟨k,_,_,he,_⟩ := ordinary_first_hit_counts (Nat.find_spec hh)
      (fun j hj => Nat.find_min hh hj)
    exact ⟨k,by omega,Or.inl he⟩
  · intro h x hx
    change HitsOne x
    by_contra hn
    have hex : ∃ y, SectionExit y ∧ ¬HitsOne y := by
      obtain ⟨t,_,ht⟩ := miss_late_exit hx hn 0
      exact ⟨_,ht,fun hh => hn ((hits_shortcut x t).mpr hh)⟩
    obtain ⟨hy,hm⟩ := Nat.find_spec hex
    obtain ⟨k,hl,he⟩ := h _ hy
    have ht := (hits_shortcut (Nat.find hex) k).mpr.mt hm
    rcases he with he|he
    · exact ht ⟨0,he⟩
    exact Nat.find_min hex hl ⟨he,ht⟩

/-- 任取有限未来及高度下界，存在具有该未来的出口。
出口之前的连续访问可以任意长，且每一步都属于原来较小的截面。 -/
theorem sectionExit_any_future (L d a B : ℕ) :
    ∃ x y : ℕ, B < x ∧ B < y ∧ (∀ t ≤ L, FastSection (shortcut^[t] x)) ∧
      shortcut^[L] x = 2*y ∧ SectionExit y ∧ y ≡ a [MOD 2^d] ∧ inputWord d y = inputWord d a := by
  obtain ⟨x,hx,hv,_,hc,_⟩ := section_run_any_future L (d+1) (2*a) (2*B+1)
  rw [pow_succ'] at hc
  have he : 2 ∣ shortcut^[L] x := by
    have h := hc.of_dvd (dvd_mul_right 2 (2^d))
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨y,hy⟩ := he
  rw [hy] at hc
  have hm : y ≡ a [MOD 2^d] := (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp hc
  obtain ⟨u,_,hu,ht,_⟩ := section_run_height hv
  have hle : x+1 ≤ shortcut^[L] x+1 := by
    rw [hu,ht,pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have hf := (hv L le_rfl).flexible
  rw [hy] at hf
  exact ⟨x,y,by omega,by omega,hv,hy,hf,hm,inputWord_eq_iff.mpr hm⟩

end FormalDerivativeCollatz.Coupling
