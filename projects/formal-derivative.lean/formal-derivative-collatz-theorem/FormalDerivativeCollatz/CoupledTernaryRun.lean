import FormalDerivativeCollatz.CoupledTernaryClocks

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 第一层中，恰有一次奇输入的历史必须只有一步。 -/
theorem FastSection.mod_three {z : ℕ} (hz : FastSection z) : z%3 = 2 := by
  classical
  obtain ⟨m, hm, _, hv⟩ := hz
  have hw := (mem_filter.mp (hv 1 hm (by decide))).2
  obtain ⟨s,hs,ha⟩ := hw.2 1 (by decide) (by decide)
  obtain ⟨u,hu,he,ho⟩ := (arrival_iff_binary hw.1).mp (ha.extend (show s ≤ 1 by omega))
  have ht : ∀ v : Fin 2, oddSteps 1 v.val = 1 → shortcut^[1] v.val = 2 := by decide
  have hy : shortcut^[1] u = 2 := ht ⟨u, hu⟩ ho
  rw [he, pow_one, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^(5*1))] at hy
  exact hy

theorem FastSection.next_odd {z : ℕ} (hz : FastSection z) (hn : FastSection (shortcut z)) :
    z%2 = 1 := by
  have h3 := hz.mod_three
  have h3' := hn.mod_three
  by_contra! hh
  have he : z%2 = 0 := by omega
  have hs := twice_shortcut z
  rw [he,pow_zero,one_mul] at hs
  omega

/-- 连续访问的长度受实际起点加一的二进阶限制。 -/
theorem section_run_divides {x L : ℕ} (hv : ∀ t ≤ L, FastSection (shortcut^[t] x)) :
    2^L ∣ x+1 := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have hh : FastSection (shortcut x) := hv 1 (by omega)
    have ho := FastSection.next_odd (show FastSection x from hv 0 (by omega)) hh
    have hd : 2^L ∣ shortcut x+1 := ih (fun t ht => by
      rw [← iterate_succ_apply]
      exact hv _ (by omega))
    have he : 2*(shortcut x+1) = 3*(x+1) := by
      have h := twice_shortcut x
      rw [ho,pow_one] at h
      omega
    have h := Nat.mul_dvd_mul_left 2 hd
    rw [he,← pow_succ'] at h
    exact (coprime_two_pow_three (L+1)).dvd_of_dvd_mul_left h

/-- 不管未来分支如何，若截面中连续出现 L+1 个整数，
第一个整数加一至少是 3·2^L，同时有精确的三进平移公式。 -/
theorem section_run_height {x L : ℕ} (hv : ∀ t ≤ L, FastSection (shortcut^[t] x)) :
    ∃ u > 0, x+1 = 3*2^L*u ∧ shortcut^[L] x+1 = 3^(L+1)*u ∧ oddSteps L x = L := by
  have ht := (show FastSection x from hv 0 (Nat.zero_le _)).mod_three
  obtain ⟨u,hu⟩ := ((coprime_two_pow_three L).symm.mul_dvd_of_dvd_of_dvd
    (show 3 ∣ x+1 by omega) (section_run_divides hv))
  have hp : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hu
  have he : x+1 = 2^L*(3*u) := by rw [hu]; ring
  obtain ⟨ha,hb⟩ := shifted_odd_run L he
  exact ⟨u,hp,hu,by rw [ha,pow_succ,mul_assoc],hb⟩

end FormalDerivativeCollatz.Coupling
