import FormalDerivativeCollatz.CoupledTernaryOneEven
import FormalDerivativeCollatz.TernaryOrder

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1000000

private theorem dyadic_turn (L : ℕ) : 3^(2^L) ≡ 1 [MOD 2^L] := by
  induction L with
  | zero => decide
  | succ L ih =>
    have he : 2^L ∣ 3^(2^L)-1 := (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ 3^(2^L))).mp ih.symm
    have hp : 2 ∣ 3^(2^L)+1 := by
      have := Nat.odd_iff.mp ((by decide : Odd 3).pow (n := 2^L))
      omega
    have h := Nat.mul_dvd_mul he hp
    have eq : (3^(2^L)-1)*(3^(2^L)+1) = 3^(2^L*2)-1 := by
      have : 1 ≤ (3:ℕ)^(2^L) := Nat.succ_le_of_lt (by positivity)
      rw [pow_mul, sq, Nat.sub_mul, Nat.mul_add, mul_one, one_mul]
      omega
    rw [eq, ← pow_succ] at h
    rw [pow_succ 2 L]
    exact ((Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ 3^(2^L*2))).mpr h).symm

/-- 可同时把 3 的幂固定在指定二进精度的一，并让 2 的幂满足插入偶步的条件。 -/
theorem one_even_clocks {M : ℕ} (hu : M%3 = 2) (j L B : ℕ) :
    ∃ k > B, 3^k ≡ 1 [MOD 2^L] ∧ 3^j ∣ 2^(k+1)*M-1 := by
  obtain ⟨h,w,_,he⟩ := hit_ternary_target (show (2*M)%3 ≠ 0 by omega)
    (by decide : 1%3 ≠ 0) (j+1) 0
  have hm : 2^h*(2*M) ≡ 1 [MOD 3^(j+1)] := by
    rw [he,Nat.ModEq,Nat.add_mul_mod_self_left]
  have hh : 2 ∣ h := by
    have hf := hm.of_dvd (dvd_pow_self 3 (by omega : j+1 ≠ 0))
    have hg : 2*M ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have h1 : 2^h ≡ 1 [MOD 3] := by simpa using (hg.mul_left (2^h)).symm.trans hf
    simpa using (ternary_order_two 0 h).mp h1
  obtain ⟨a,rfl⟩ := hh
  have cop := (coprime_two_pow_three L).pow_right j
  obtain ⟨p, hp, ha⟩ := Nat.chineseRemainder cop 0 a
  let q := p + 2^L * 3^j * (B+a+1)
  have hq : B+a+1 ≤ q :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^L * 3^j)).trans (Nat.le_add_left _ p)
  have hdiv : 2^L ∣ q := dvd_add (Nat.modEq_zero_iff_dvd.mp hp)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hqa : a ≡ q [MOD 3^j] := by
    unfold q
    rw [mul_comm (2^L),mul_assoc, Nat.ModEq,Nat.add_mul_mod_self_left]
    exact ha.symm
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (show a ≤ q by omega)).mp hqa
  refine ⟨2*q,by omega,?_,?_⟩
  · obtain ⟨c,hc⟩ := dvd_mul_of_dvd_right hdiv 2
    rw [hc,pow_mul]
    simpa using (dyadic_turn L).pow c
  · have hs : 2^(2*q) ≡ 2^(2*a) [MOD 3^(j+1)] := by
      rw [show 2*q = 2*a+2*3^j*d by rw [mul_assoc 2 (3^j) d]; omega]
      exact (ternary_power_gap _ _ _).mpr (dvd_mul_right _ _)
    have hr := ((hs.mul_right (2*M)).trans hm).of_dvd (pow_dvd_pow 3 (Nat.le_succ j))
    rw [pow_succ, mul_assoc]
    have hp' : 0 < M := by omega
    exact (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity) : 1 ≤ 2^(2*q)*(2*M))).mp hr.symm

/-- 任意长的完整截面连续访问可以和任意给定的后续二进低位同时实现。
同一条整数历史提供全部时刻和全部深度的见证。 -/
theorem section_run_any_future (L d a B : ℕ) :
    ∃ x > B, (∀ t ≤ L, FastSection (shortcut^[t] x)) ∧
      oddSteps L x = L ∧ shortcut^[L] x ≡ a [MOD 2^d] ∧
      inputWord d (shortcut^[L] x) = inputWord d a := by
  obtain ⟨N,hd,hn⟩ := Nat.chineseRemainder (coprime_two_pow_three d) (a+1) 2
  have hu : N%3 = 2 := hn
  have hp : 0 < N := by omega
  let j := 3^4*(2^L*N)
  have hj : 3^4*(2^L*N) < 3^j := Nat.lt_pow_self (by decide)
  obtain ⟨K,hK,hc,hv⟩ := one_even_clocks hu j d (B+L+1)
  let k := K-L
  have hk : B+1 < k := by unfold k; omega
  have he : k+L = K := by unfold k; omega
  let x := 2^L*(3^k*N)-1
  have hl : k < 2^L*(3^k*N) := calc
    _ < 3^k := Nat.lt_pow_self (by decide)
    _ ≤ 3^k*N := Nat.le_mul_of_pos_right _ hp
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hx : x+1 = 2^L*(3^k*N) := by unfold x; omega
  obtain ⟨hterm,ho⟩ := shifted_odd_run L hx
  have hmod : shortcut^[L] x ≡ a [MOD 2^d] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [hterm, ← mul_assoc, ← pow_add, add_comm L k, he]
    simpa using (hc.mul hd)
  refine ⟨x,by omega,?_,ho,hmod,inputWord_eq_iff.mpr hmod⟩
  intro t ht
  have hw : x+1 = 2^t*(2^(L-t)*(3^k*N)) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, hx]
  have hy : shortcut^[t] x+1 = 3^(k+t)*(2^(L-t)*N) := by
    rw [(shifted_odd_run t hw).1, pow_add]; ring
  apply one_even_section (by omega : 0 < k+t) hy (j := j) _ (by positivity)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le L t)))) hj
  · rw [← mul_assoc, ← pow_add, show k+t+1+(L-t) = K+1 by omega]
    exact hv

end FormalDerivativeCollatz.Coupling
