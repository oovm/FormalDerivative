import FormalDerivativeCollatz.CoupledExitReturn

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 一段全奇历史的富余步数可以支付更早的任意逆路径。
要求的是实际来源 u 与三互素，不能只检查终点。 -/
theorem flexible_of_odd_history {u z k j : ℕ} (hu : u%3 ≠ 0)
    (ht : shortcut^[k] u = z) (ho : oddSteps k u = k)
    (hl : z < 3^(k+j)) (hk : 4*j < k) (hd : 5 ≤ k+j) :
    FlexibleSection z := by
  have hp : 0 < u := by omega
  have ha : Arrival z k k := ⟨u,hp,ht,ho⟩
  refine ⟨k+j,hd,hl,?_⟩
  intro b hb hb'
  rcases le_or_gt b k with h|h
  · obtain ⟨s,hs,he⟩ := ha.trim h
    exact ⟨s,by omega,he⟩
  obtain ⟨s,hs,v,hv,he,hr⟩ := arrival_exists_unit hu (b-k)
  refine ⟨s+k,by omega,v,hv,?_,?_⟩
  · rw [add_comm,iterate_add_apply,he,ht]
  · rw [oddSteps_concat,he,hr,ho]; omega

/-- 在与预定二进精度成正比的位数内实现任意未来。
所有 2^d 个余类在每个 j ≥ d+2 的同一高度带中均有出口。 -/
theorem sectionExit_binary_band (d a j : ℕ) (hj : d+2 ≤ j) :
    ∃ y : ℕ, 3^(5*j) ≤ 2*y+1 ∧ 2*y+1 < 3^(6*j) ∧ SectionExit y ∧
      y ≡ a [MOD 2^d] ∧ inputWord d y = inputWord d a := by
  let k := 5*j
  have hk : 4*j < k := by unfold k; omega
  have cop := coprime_two_pow_three (d+1)
  have hcop := cop.pow_right k
  obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder hcop (2*a+1) 0
  have hvd : 3^k ∣ v := Nat.modEq_zero_iff_dvd.mp hv'
  obtain ⟨r,hr⟩ := hvd
  rw [hr] at hv
  let c := if k%2 = 0 then 2 else 1
  have hc : c%3 ≠ 0 := by unfold c; split <;> decide
  let w := (Nat.chineseRemainder cop r c).val
  have hw : w ≡ r [MOD 2^(d+1)] := (Nat.chineseRemainder cop r c).prop.1
  have hw' : w ≡ c [MOD 3] := (Nat.chineseRemainder cop r c).prop.2
  have hp : 0 < w := by
    change w%3 = c%3 at hw'
    omega
  have hsize : w < 3^j := calc
    _ < 2^(d+1)*3 := Nat.chineseRemainder_lt_mul cop _ _ (by positivity) (by decide)
    _ ≤ 3^(d+1)*3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ 3^j := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hj
  have hmod := (hw.mul_left (3^k)).trans hv
  have hodd : (3^k*w)%2 = 1 := by
    have h2 := hmod.of_dvd (dvd_pow_self 2 (by omega : d+1 ≠ 0))
    change (3^k*w)%2 = (2*a+1)%2 at h2
    omega
  let y := (3^k*w)/2
  have hy : 2*y+1 = 3^k*w := by unfold y; omega
  have hlu : 2*y+1 < 3^(k+j) := by
    rw [hy,pow_add]; exact Nat.mul_lt_mul_of_pos_left hsize (by positivity)
  have hya : y ≡ a [MOD 2^d] := by
    rw [← hy,pow_succ'] at hmod
    exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
      (Nat.ModEq.add_right_cancel' 1 hmod)
  refine ⟨y,by rw [hy]; exact Nat.le_mul_of_pos_right _ hp,
    by rw [show 6*j = k+j by unfold k; omega]; exact hlu,?_,hya,inputWord_eq_iff.mpr hya⟩
  have ha : 2^k*w > 0 := by positivity
  let u := 2^k*w-1
  have hu : u+1 = 2^k*w := Nat.sub_add_cancel ha
  have hunit : u%3 ≠ 0 := by
    have he : (2^(2*(k/2)))%3 = 1 := by rw [pow_mul,Nat.pow_mod]; simp
    change w%3 = c%3 at hw'
    have ht : (2^k*w)%3 = 2 := by
      rw [Nat.mul_mod,hw']
      unfold c
      split
      · rw [show k = 2*(k/2) by omega,he]
      · rw [show k = 2*(k/2)+1 by omega,pow_succ, Nat.mul_mod (2^(2*(k/2))) 2 3,he]
    omega
  obtain ⟨hz,ho⟩ := shifted_odd_run k hu
  exact flexible_of_odd_history (j := j) hunit (by omega : shortcut^[k] u = 2*y)
    ho (by omega) hk (by omega)

end FormalDerivativeCollatz.Coupling
