import FormalDerivativeCollatz.CoupledTernaryExit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1000000

/-- 从 y 起计时。在 t 之前没有再次经过出口，允许 t 本身为出口。 -/
def BeforeNextExit (y t : ℕ) : Prop :=
  ∀ i, 0 < i → i < t → ¬SectionExit (shortcut^[i] y)

/-- 将既有的逆路径、从 2y 到 y 的偶步、y 的整段历史接在一起。 -/
theorem Arrival.follow_exit {y s b : ℕ} (h : Arrival (2*y) s b) (t : ℕ) :
    Arrival (shortcut^[t] y) (s+1+t) (b+oddSteps t y) := by
  obtain ⟨v,hv,he,ho⟩ := h
  have hy : shortcut (2*y) = y := by simp [shortcut]
  refine ⟨v,hv,?_,?_⟩
  · rw [add_comm (s+1),iterate_add_apply,iterate_succ_apply',he,hy]
  · rw [oddSteps_concat,iterate_succ_apply',he,hy,oddSteps_succ,he,ho]
    simp

private theorem section_height {y d : ℕ} (hy : y < 3^d) (t : ℕ) :
    shortcut^[t] y < 3^(d+oddSteps t y) := by
  induction t with
  | zero => simpa [oddSteps] using hy
  | succ t ih =>
    have he := twice_shortcut (shortcut^[t] y)
    rw [iterate_succ_apply',oddSteps_succ,← add_assoc,pow_add _ (d+oddSteps t y)]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] y) with h|h <;>
      rw [h] at he ⊢ <;> simp only [pow_zero,pow_one,mul_one,one_mul] at he ⊢ <;> omega

/-- 纪录超出一次偶步的代价后，所有深度都符合截面条件。
短后缀直接取自主轨道，较长的历史经由同一个出口拼接。 -/
theorem SectionExit.record_enters {y t : ℕ} (hy : SectionExit y)
    (hr : t ∈ fastTimes y t) (hf : 5*t+5 < 8*oddSteps t y) :
    FlexibleSection (shortcut^[t] y) := by
  have hp : 0 < y := lt_trans (by decide : 0 < 1) hy.spec.1
  obtain ⟨d,hd,hu,hv⟩ := hy
  refine ⟨d+oddSteps t y,by omega,section_height (show y < 3^d by omega) t,?_⟩
  intro b hb hb'
  by_cases hl : b ≤ oddSteps t y
  · obtain ⟨_,s,_,_,hs,ha⟩ := fastTimes_suffix hp hr hb' hl
    exact ⟨s,hs,ha⟩
  · obtain ⟨s,hs,ha⟩ := hv (b-oddSteps t y) (by omega) (by omega)
    have hc := ha.follow_exit t
    rw [Nat.sub_add_cancel (by omega : oddSteps t y ≤ b)] at hc
    exact ⟨_,by omega,hc⟩

/-- 在下一个出口以前，进入截面之后只能走奇步，直至最后一步除二。 -/
theorem BeforeNextExit.persist {y n i t : ℕ} (hn : BeforeNextExit y n)
    (hi : FlexibleSection (shortcut^[i] y)) (hit : i ≤ t) (ht : t < n) :
    FlexibleSection (shortcut^[t] y) := by
  induction t, hit using Nat.le_induction with
  | base => exact hi
  | succ t _ ih =>
    have h := ih (by omega)
    rw [iterate_succ_apply']
    apply h.next_iff.mpr
    by_contra! he
    have hh := twice_shortcut (shortcut^[t] y)
    rw [show shortcut^[t] y % 2 = 0 by omega,pow_zero,one_mul,add_zero] at hh
    apply hn (t+1) (by omega) ht
    rwa [SectionExit,iterate_succ_apply',hh]

/-- 只要尚未再次退出，一旦累计分数越过 5 就必已重入截面。
这里不要求观察时刻本身是纪录。 -/
theorem SectionExit.above_budget {y t n : ℕ} (hy : SectionExit y)
    (hn : BeforeNextExit y n) (ht : t < n) (hf : 5*t+5 < 8*oddSteps t y) :
    FlexibleSection (shortcut^[t] y) := by
  have hex : ∃ i : ℕ, 5*i+5 < 8*oddSteps i y := ⟨t,hf⟩
  have hc := Nat.find_spec hex
  have hr : Nat.find hex ∈ fastTimes y (Nat.find hex) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro i hi
    have := Nat.find_min hex hi
    omega
  exact hn.persist (hy.record_enters hr hc) (Nat.find_min' hex hf) ht

/-- 在下一个出口之前，每个已经完成的偶步都将前缀分数压回非正。 -/
theorem SectionExit.even_budget {y t n : ℕ} (hy : SectionExit y)
    (hn : BeforeNextExit y n) (ht : t+1 < n) (he : shortcut^[t] y % 2 = 0) :
    8*oddSteps (t+1) y ≤ 5*(t+1) := by
  rw [oddSteps_succ,he]
  by_contra! hh
  have hc := hy.above_budget hn (show t < n by omega) (by omega)
  have hs := twice_shortcut (shortcut^[t] y)
  rw [he,pow_zero,one_mul,add_zero] at hs
  apply hn (t+1) (by omega) ht
  rwa [SectionExit,iterate_succ_apply',hs]

end FormalDerivativeCollatz.Coupling
