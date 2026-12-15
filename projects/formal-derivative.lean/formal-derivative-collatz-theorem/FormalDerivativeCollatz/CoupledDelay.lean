import FormalDerivativeCollatz.CoupledGap

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Common powers of two measure the waiting time before the
difference of the two odd counts can change. -/

def joint (d : ℕ) (e : ℤ) : ℕ :=
  Nat.findGreatest (fun k => (2:ℤ)^k ∣ e ∧ (2:ℤ)^k ∣ 3^d-1) (2*d)

theorem joint_le (d : ℕ) (e : ℤ) : joint d e ≤ 2*d := Nat.findGreatest_le _

theorem joint_spec (d : ℕ) (e : ℤ) :
    (2:ℤ)^joint d e ∣ e ∧ (2:ℤ)^joint d e ∣ 3^d-1 :=
  Nat.findGreatest_spec (P := fun k => (2:ℤ)^k ∣ e ∧ (2:ℤ)^k ∣ 3^d-1)
    (m := 0) (Nat.zero_le (2*d)) (by simp)

private theorem joint_max {d k : ℕ} {e : ℤ} (hd : 0 < d)
    (he : (2:ℤ)^k ∣ e) (h3 : (2:ℤ)^k ∣ 3^d-1) : k ≤ joint d e := by
  have hb := Int.le_of_dvd (sub_pos.mpr (one_lt_pow₀ (by decide : (1:ℤ) < 3) hd.ne')) h3
  have hle : k ≤ 2*d := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp
    rw [pow_mul]
    exact hb.trans ((sub_le_self _ (by decide : (0:ℤ) ≤ 1)).trans
      (pow_le_pow_left₀ (by decide) (by decide) _))
  exact Nat.le_findGreatest hle ⟨he,h3⟩

private theorem joint_down {d k : ℕ} {e : ℤ} (hk : k ≤ joint d e) :
    (2:ℤ)^k ∣ e ∧ (2:ℤ)^k ∣ 3^d-1 :=
  ⟨dvd_trans (pow_dvd_pow _ hk) (joint_spec d e).1,
   dvd_trans (pow_dvd_pow _ hk) (joint_spec d e).2⟩

/-- At a hold, both indices weakly decrease and at least one drops. -/
theorem joint_delay {d : ℕ} {e : ℤ} (hd : 0 < d) (he : e%2 = 0) :
    joint d (e/2) + joint d ((3*e+1-3^d)/2) + 1 ≤ 2*joint d e := by
  let f := e/2
  let g := (3*e+1-3^d)/2
  have hf : e = 2*f := by unfold f; omega
  have ho : ((3:ℤ)^d)%2 = 1 := by exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
  have hg : 3*e = 2*g + (3^d-1) := by unfold g; omega
  have hp : joint d f ≤ joint d e :=
    joint_max hd (hf.symm ▸ dvd_mul_of_dvd_right (joint_spec d f).1 2) (joint_spec d f).2
  have hq : joint d g ≤ joint d e := by
    have ht : (2:ℤ)^joint d g ∣ 3*e := by
      rw [hg]
      exact dvd_add (dvd_mul_of_dvd_right (joint_spec d g).1 2) (joint_spec d g).2
    have hcop : IsCoprime ((2:ℤ)^joint d g) 3 :=
      (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow_left
    exact joint_max hd (hcop.dvd_of_dvd_mul_left ht) (joint_spec d g).2
  change joint d f + joint d g + 1 ≤ _
  by_contra! h
  have h₁ := (joint_down (by omega : joint d e ≤ joint d f)).1
  have h₂ := (joint_down (by omega : joint d e ≤ joint d g)).1
  have h₃ : (2:ℤ)^(joint d e+1) ∣ e := by
    rw [pow_succ']
    exact dvd_trans (mul_dvd_mul_left 2 h₁) (dvd_of_eq hf.symm)
  have h₄ : (2:ℤ)^(joint d e+1) ∣ 3^d-1 := by
    rw [show (3:ℤ)^d-1 = 3*e-2*g by omega]
    exact dvd_sub (dvd_mul_of_dvd_right h₃ _) (by rw [pow_succ']; exact mul_dvd_mul_left _ h₂)
  exact Nat.not_succ_le_self _ (joint_max hd h₃ h₄)

end FormalDerivativeCollatz.Coupling
