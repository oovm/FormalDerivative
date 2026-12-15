import FormalDerivativeCollatz.CoupledExitBand

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 把预定出口的二进低位向前移过 k 个奇步及一个偶步。
不给出任何关于该出口是否归一的假设。 -/
theorem exit_factor_prepend (k d a : ℕ) :
    ∃ c : ℕ, ∀ y : ℕ, y ≡ c [MOD 2^(k+1+d)] →
      ∃ u, y+1 = 2^k*u ∧ u%2 = 1 ∧ 3^k*u ≡ 2*a+1 [MOD 2^(d+1)] := by
  have cop := (coprime_two_pow_three (d+1)).pow_right k
  obtain ⟨v,hv,hd⟩ := Nat.chineseRemainder cop (2*a+1) 0
  obtain ⟨w,hw⟩ := Nat.modEq_zero_iff_dvd.mp hd
  rw [hw] at hv
  have hodd {p : ℕ} (h : 3^k*p ≡ 2*a+1 [MOD 2^(d+1)]) : p%2 = 1 := by
    have hh := h.of_dvd (dvd_pow_self 2 (by omega : d+1 ≠ 0))
    have hp : (3^k*p)%2 = p%2 := by simp [Nat.mul_mod,Nat.pow_mod]
    change (3^k*p)%2 = (2*a+1)%2 at hh
    omega
  have hw' : 0 < w := by have := hodd hv; omega
  have hp : 0 < 2^k*w := by positivity
  refine ⟨2^k*w-1,?_⟩
  intro y hc
  have hh := hc.add_right 1
  rw [Nat.sub_add_cancel hp,show k+1+d = k+(d+1) by omega,pow_add] at hh
  have hd' : 2^k ∣ y+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨u,hu⟩ := hd'
  rw [hu] at hh
  have hc' : u ≡ w [MOD 2^(d+1)] :=
    (Nat.ModEq.mul_left_cancel_iff' (by positivity : 2^k ≠ 0)).mp hh
  have hmod := (hc'.mul_left (3^k)).trans hv
  exact ⟨u,hu,hodd hmod,hmod⟩

theorem exit_word_prepend (k d a : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℕ, ∀ y : ℕ, SectionExit y → y ≡ c [MOD 2^(k+1+d)] →
      NextSectionExit y (k+1) ∧ y < shortcut^[k+1] y ∧
      shortcut^[k+1] y ≡ a [MOD 2^d] := by
  obtain ⟨c,hc⟩ := exit_factor_prepend k d a
  refine ⟨c,?_⟩
  intro y hy heq
  obtain ⟨u,hu,ho,hmod⟩ := hc y heq
  obtain ⟨hn,he,hg⟩ := hy.odd_return hk hu ho
  rw [← he,pow_succ' 2 d] at hmod
  exact ⟨hn,hg,(Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)).mp
    (Nat.ModEq.add_right_cancel' 1 hmod)⟩

/-- 每一项是一次相邻出口之间的奇步数，末端附带预定的二进余数。 -/
def ExitChain (d a : ℕ) : List ℕ → ℕ → Prop
  | [], y => SectionExit y ∧ y ≡ a [MOD 2^d]
  | k::ks, y => NextSectionExit y (k+1) ∧ y < shortcut^[k+1] y ∧
      ExitChain d a ks (shortcut^[k+1] y)

/-- 不论预先指定怎样的相邻间隔序列，只要每个间隔至少三步，
一个模二幂的起点条件就能保证所有退出都严格升高。 -/
theorem exit_chain_word (ks : List ℕ) (d a : ℕ) (hk : ∀ k ∈ ks, 2 ≤ k) :
    ∃ c : ℕ, ∀ y : ℕ, SectionExit y → y ≡ c [MOD 2^(ks.sum+ks.length+d)] →
      ExitChain d a ks y := by
  induction ks with
  | nil =>
    exact ⟨a,fun y hy hc => ⟨hy,by simpa using hc⟩⟩
  | cons k ks ih =>
    obtain ⟨w,hw⟩ := ih (fun l hl => hk l (by simp [hl]))
    obtain ⟨c,hc⟩ := exit_word_prepend k (ks.sum+ks.length+d) w (hk k (by simp))
    refine ⟨c,fun y hy hh => ?_⟩
    rw [List.sum_cons,List.length_cons,show k+ks.sum+(ks.length+1)+d =
      k+1+(ks.sum+ks.length+d) by omega] at hh
    obtain ⟨hn,hg,he⟩ := hc y hy hh
    exact ⟨hn,hg,hw _ hn.2.2.2 he⟩

/-- 在同一高度带实现整串首次返回，并任意指定最后一个出口的有限未来。
位数上界只取决于总步数加未来精度。 -/
theorem exit_chain_band (ks : List ℕ) (d a j : ℕ) (hk : ∀ k ∈ ks, 2 ≤ k)
    (hj : ks.sum+ks.length+d+2 ≤ j) :
    ∃ y : ℕ, 3^(5*j) ≤ 2*y+1 ∧ 2*y+1 < 3^(6*j) ∧ ExitChain d a ks y := by
  obtain ⟨c,hc⟩ := exit_chain_word ks d a hk
  obtain ⟨y,hl,hu,hy,he,_⟩ := sectionExit_binary_band _ c _ hj
  exact ⟨y,hl,hu,hc y hy he⟩

end FormalDerivativeCollatz.Coupling
