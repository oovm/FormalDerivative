import FormalDerivativeCollatz.CoupledExitInverse

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 即使两个来源都没有全奇相邻前驱，仍可以在同一高度带内
任意指定较小者的二进低位。 -/
theorem exitRoot_pair_band (d a j : ℕ) (hj : d+5 ≤ j) :
    ∃ x : ℕ, 3^(6*j) ≤ 2*x+1 ∧ 2*(3*x+1)+1 < 3^(7*j) ∧
      ExitRoot x ∧ ExitRoot (3*x+1) ∧ x ≡ a [MOD 2^d] := by
  let m := 6*j
  have cop := (coprime_two_pow_three (d+1)).pow_right (m+2)
  let v := (Nat.chineseRemainder cop (2*a+1) (3^m*4)).val
  have hv : v ≡ 2*a+1 [MOD 2^(d+1)] := (Nat.chineseRemainder cop (2*a+1) (3^m*4)).prop.1
  have hc : v ≡ 3^m*4 [MOD 3^(m+2)] := (Nat.chineseRemainder cop (2*a+1) (3^m*4)).prop.2
  have hl : v < 2^(d+1)*3^(m+2) :=
    Nat.chineseRemainder_lt_mul cop _ _ (by positivity) (by positivity)
  rw [pow_add 3 m 2] at hc hl
  have hd : 3^m ∣ v := Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨w,hw⟩ := hd
  rw [hw] at hc hl
  have hr : w ≡ 4 [MOD 9] := (Nat.ModEq.mul_left_cancel_iff' (by positivity : 3^m ≠ 0)).mp hc
  change w%9 = 4%9 at hr
  have hp : 0 < w := by omega
  have hsize : w < 2^(d+1)*9 := by
    rw [mul_left_comm (2^(d+1))] at hl
    exact Nat.lt_of_mul_lt_mul_left hl
  have hs : 3*(3*w) < 3^j := calc
    _ < 3*(3*(3^(d+1)*9)) := by
      have hlt := hsize.trans_le (Nat.mul_le_mul_right 9
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (d+1)))
      omega
    _ = 3^(d+1+4) := by rw [pow_add _ (d+1)]; ring
    _ ≤ 3^j := Nat.pow_le_pow_right (by decide) (by omega)
  have hpar := hv.of_dvd (dvd_pow_self 2 (by omega : d+1 ≠ 0))
  change v%2 = (2*a+1)%2 at hpar
  let x := v/2
  have he : 2*x+1 = v := by unfold x; omega
  have hex := he.trans hw
  have hmod : (2^m*w)%9 = 4 := by
    have hu : 2^m%9 = 1 := by unfold m; rw [pow_mul,Nat.pow_mod]; norm_num
    rw [Nat.mul_mod,hu,hr]
  have hm : 4*j < m-1 := by unfold m; omega
  have hx : 2*x+1 = 3^(m-1)*(3*w) := by
    rw [hex,← mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ m by omega)]
  have hy : 2*(3*x+1)+1 = 3^(m-1)*(3*(3*w)) := by
    rw [mul_left_comm (3^(m-1)) 3,← hx]; ring
  have ha := (sectionExit_long_history hm (by omega) hp (by omega) hx).1
  obtain ⟨hb,hup⟩ := sectionExit_long_history hm (by omega) (by omega) hs hy
  obtain ⟨hu,ht⟩ := exitRoot_pair_of_residue ha hb hex hmod
  refine ⟨x,?_,?_,hu,ht,?_⟩
  · rw [hex]
    exact Nat.le_mul_of_pos_right _ hp
  · exact hup.trans_le (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  rw [← he,pow_succ'] at hv
  exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
    (Nat.ModEq.add_right_cancel' 1 hv)

/-- 两个根出口第一步合流，下一次退出同时严格升高。
指定后续各相邻间隔与最后余数，结论对所有足够大的高度带成立。 -/
theorem exitRoot_pair_chain (k : ℕ) (ks : List ℕ) (d a j : ℕ) (hk : 5 ≤ k)
    (hs : ∀ l ∈ ks, 2 ≤ l) (hj : k+1+(ks.sum+ks.length+d)+5 ≤ j) :
    ∃ x : ℕ, 3^(6*j) ≤ 2*x+1 ∧ 2*(3*x+1)+1 < 3^(7*j) ∧
      ExitRoot x ∧ ExitRoot (3*x+1) ∧ OddExitRun x k ∧
      NextSectionExit (3*x+1) (k+1) ∧ shortcut^[k+1] (3*x+1) = shortcut^[k+1] x ∧
      3*x+1 < shortcut^[k+1] x ∧ ExitChain d a ks (shortcut^[k+1] x) := by
  obtain ⟨b,hb⟩ := exit_chain_word ks d a hs
  obtain ⟨c,hc⟩ := exit_factor_prepend k (ks.sum+ks.length+d) b
  obtain ⟨x,hl,hu,hx,hy,he⟩ := exitRoot_pair_band _ c j hj
  obtain ⟨w,hw,ho,hmod⟩ := hc x he
  have hr := oddExitRun_of_factor hx.1 (by omega : 2 ≤ k) hw ho
  obtain ⟨hn,ht⟩ := hr.twin hy.1
  obtain ⟨hz,heq,_⟩ := hx.1.odd_return (by omega : 2 ≤ k) hw ho
  refine ⟨x,hl,hu,hx,hy,hr,hn,ht,hr.threshold.2 hk,hb _ hz.2.2.2 ?_⟩
  rw [← heq,pow_succ'] at hmod
  exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
    (Nat.ModEq.add_right_cancel' 1 hmod)

end FormalDerivativeCollatz.Coupling
