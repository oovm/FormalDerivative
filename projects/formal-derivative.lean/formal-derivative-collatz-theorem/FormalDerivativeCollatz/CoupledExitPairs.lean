import FormalDerivativeCollatz.CoupledExitTwin

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 平移后含一层额外三因子，倒退 m 个奇步得到与三互素的真实来源。 -/
theorem sectionExit_long_history {m j y r : ℕ} (hm : 4*j < m) (hd : 5 ≤ m+j)
    (hr : 0 < r) (hb : 3*r < 3^j) (hy : 2*y+1 = 3^m*(3*r)) :
    SectionExit y ∧ 2*y+1 < 3^(m+j) := by
  have hu : 2*y+1 < 3^(m+j) := by
    rw [hy,pow_add]
    exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
  let u := 2^m*(3*r)-1
  have heq : u+1 = 2^m*(3*r) :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < 2^m*(3*r)))
  have hmod : u%3 ≠ 0 := by
    have hd' : 3 ∣ u+1 := by rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    omega
  obtain ⟨hz,ho⟩ := shifted_odd_run m heq
  refine ⟨flexible_of_odd_history (j := j) hmod (by omega : shortcut^[m] u = 2*y)
    ho (by omega) hm hd,hu⟩

/-- 在同一个高度带同时实现 x 和 3x+1 的出口资格，保留 x 的任意低位。
两个终点的平移坐标相差三倍，故可以共用同一段全奇历史的长度。 -/
theorem sectionExit_pair_band (d a j : ℕ) (hj : d+3 ≤ j) :
    ∃ x : ℕ, 3^(5*j) ≤ 2*x+1 ∧ 2*(3*x+1)+1 < 3^(6*j) ∧
      SectionExit x ∧ SectionExit (3*x+1) ∧ x ≡ a [MOD 2^d] := by
  let m := 5*j
  have hm : 4*j < m := by unfold m; omega
  have cop := (coprime_two_pow_three (d+1)).pow_right (m+1)
  let v := (Nat.chineseRemainder cop (2*a+1) 0).val
  have hv : v ≡ 2*a+1 [MOD 2^(d+1)] := (Nat.chineseRemainder cop (2*a+1) 0).prop.1
  have hd : 3^(m+1) ∣ v := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder cop (2*a+1) 0).prop.2
  have hl : v < 2^(d+1)*3^(m+1) := Nat.chineseRemainder_lt_mul cop _ _ (by positivity) (by positivity)
  obtain ⟨w,hw⟩ := hd
  rw [hw,mul_comm (3^(m+1))] at hl
  have hsize : w < 2^(d+1) := lt_of_not_ge fun h => hl.not_ge (Nat.mul_le_mul_right _ h)
  have hs : 3*(3*w) < 3^j := calc
    _ < 3*(3*3^(d+1)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (hsize.trans_le (Nat.pow_le_pow_left (by decide) _)) (by decide)) (by decide)
    _ ≤ 3^j := by rw [← pow_succ',← pow_succ']; exact Nat.pow_le_pow_right (by decide) hj
  have hpar := hv.of_dvd (dvd_pow_self 2 (by omega : d+1 ≠ 0))
  change v%2 = (2*a+1)%2 at hpar
  let x := v/2
  have hx : 2*x+1 = v := by unfold x; omega
  have hp : 0 < w := by by_contra! h; rw [show w = 0 by omega,mul_zero] at hw; omega
  have he : 2*x+1 = 3^m*(3*w) := by rw [hx,hw,pow_succ,mul_assoc]
  have ht : 2*(3*x+1)+1 = 3^m*(3*(3*w)) := by
    rw [mul_left_comm (3^m) 3,← he]
    ring
  have make (y r : ℕ) (hr : 0 < r) (hb : 3*r < 3^j) (hy : 2*y+1 = 3^m*(3*r)) :
      SectionExit y ∧ 2*y+1 < 3^(6*j) := by
    rw [show 6*j = m+j by unfold m; omega]
    exact sectionExit_long_history hm (by omega) hr hb hy
  obtain ⟨hy,hup⟩ := make (3*x+1) (3*w) (by omega) hs ht
  refine ⟨x,?_,hup,(make x w hp (by omega) he).1,hy,?_⟩
  · rw [he]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [← hx,pow_succ'] at hv
  exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
    (Nat.ModEq.add_right_cancel' 1 hv)

/-- 两个真实来源取到间距下界。第一段的奇步数可指定为任意 k ≥ 5；
从共同出口起还可指定全部有限上升间隔及末端二进余数。 -/
theorem exit_pair_chain_band (k : ℕ) (ks : List ℕ) (d a j : ℕ) (hk : 5 ≤ k)
    (hs : ∀ l ∈ ks, 2 ≤ l) (hj : k+1+(ks.sum+ks.length+d)+3 ≤ j) :
    ∃ x : ℕ, 3^(5*j) ≤ 2*x+1 ∧ 2*(3*x+1)+1 < 3^(6*j) ∧ OddExitRun x k ∧
      NextSectionExit (3*x+1) (k+1) ∧ shortcut^[k+1] (3*x+1) = shortcut^[k+1] x ∧
      3*x+1 < shortcut^[k+1] x ∧ ExitChain d a ks (shortcut^[k+1] x) := by
  obtain ⟨b,hb⟩ := exit_chain_word ks d a hs
  obtain ⟨c,hc⟩ := exit_factor_prepend k (ks.sum+ks.length+d) b
  obtain ⟨x,hl,hu,hx,hy,he⟩ := sectionExit_pair_band _ c j hj
  obtain ⟨w,hw,ho,hmod⟩ := hc x he
  have hr := oddExitRun_of_factor hx (by omega : 2 ≤ k) hw ho
  obtain ⟨hn,ht⟩ := hr.twin hy
  obtain ⟨hz,heq,_⟩ := hx.odd_return (by omega : 2 ≤ k) hw ho
  refine ⟨x,hl,hu,hr,hn,ht,hr.threshold.2 hk,hb _ hz.2.2.2 ?_⟩
  rw [← heq,pow_succ'] at hmod
  exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
    (Nat.ModEq.add_right_cancel' 1 hmod)

end FormalDerivativeCollatz.Coupling
