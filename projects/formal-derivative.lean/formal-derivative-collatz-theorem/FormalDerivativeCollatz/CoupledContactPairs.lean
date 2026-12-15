import FormalDerivativeCollatz.CoupledContactBranch

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The total number q of inverse odd steps includes the final step modulo nine. -/
def BranchPoint (A h q u : ℕ) : Prop :=
  ∃ w, u+1 = 2^A*w ∧ 3 ∣ w ∧ 0 < w ∧ 2^(7*q)*(2^h-1) ≤ 3^q*(w-1) ∧
    3^q*w ≤ 2^(7*q)*2^h ∧ ByTick w (8*q+h)

theorem branch_set (A h : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ S : Finset ℕ, S.card = 2^(q-1) ∧ ∀ u ∈ S, BranchPoint A h q u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨W,hc,hw⟩ := three_hit_tree h r
  let f := fun w : ℕ => 2^A*w-1
  have hf (w : ℕ) (ha : w ∈ W) : f w+1 = 2^A*w := by
    have := (hw w ha).2.1
    exact Nat.sub_add_cancel (show 0 < 2^A*w by positivity)
  have hi : Set.InjOn f (↑W : Set ℕ) := by
    intro u h₁ v h₂ he
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos A)
      (by rw [← hf u h₁,← hf v h₂,he])
  refine ⟨W.image f,(card_image_of_injOn hi).trans hc,?_⟩
  intro u hu
  obtain ⟨w,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨hd,hp,hl,hr,j,hj,he⟩ := hw w ha
  exact ⟨w,hf w ha,hd,hp,hl,hr,j,by omega,he⟩

variable {A h q u v R L : ℕ}

theorem BranchPoint.location (hu : BranchPoint A h q u) :
    2^(A+7*q)*(2^h-1) ≤ 3^q*u ∧ 3^q*(u+1) ≤ 2^(A+7*q)*2^h := by
  obtain ⟨w,he,_,hp,hl,hr,_⟩ := hu
  have ht : 2^A*(w-1) ≤ u := by
    rw [Nat.mul_sub,Nat.mul_one]
    have : 0 < (2:ℕ)^A := by positivity
    omega
  rw [pow_add]
  constructor
  · rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hl).trans (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ ht)
  · rw [he,mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ hr

theorem BranchPoint.hit (hu : BranchPoint A h q u) :
    ByTick (u+1) (A+8*q+h) := by
  obtain ⟨w,he,_,_,_,_,j,hj,ht⟩ := hu
  exact ⟨j+A,by omega,by rw [he,iterate_add_apply,shortcut_even_run,ht]⟩

theorem BranchPoint.delay (hu : BranchPoint A h q u) (hA : 15*q+2*h+2 ≤ A)
    (hg : 2^(L-A+(15*q+2*h)) ≤ 3^A) :
    ∀ l ≤ L, ∀ m : ℕ, shortcut^[l] u ≠ shortcut^[m] (u+1) := by
  obtain ⟨w,he,hd,hp,_,hr,hh⟩ := hu
  have hw : w ≤ 2^(7*q+h) := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_left w (by positivity : 0 < 3^q)).trans hr
  have h₁ : 2^(15*q+2*h) < u := by
    have ha := Nat.pow_le_pow_right (by decide : 0 < 2) hA
    rw [pow_add _ _ 2] at ha
    have hb := Nat.le_mul_of_pos_right (2^A) hp
    have hc : 0 < (2:ℕ)^(15*q+2*h) := by positivity
    omega
  have h₂ : 2^(8*q+h)*w ≤ 2^(15*q+2*h) := by
    refine (Nat.mul_le_mul_left _ hw).trans_eq ?_
    rw [← pow_add,show 8*q+h+(7*q+h) = 15*q+2*h by omega]
  have h₃ : 2 ≤ 2^(15*q+2*h) ∨ 15*q+2*h = 0 := by
    by_cases he' : 15*q+2*h = 0
    · exact Or.inr he'
    exact Or.inl (show 2^1 ≤ (2:ℕ)^(15*q+2*h) from
      Nat.pow_le_pow_right (by decide) (by omega))
  have hb : 2 ≤ 2^(15*q+2*h) := by
    rcases h₃ with h'|h'
    · exact h'
    rw [h'] at h₂
    have := Nat.le_mul_of_pos_left w (Nat.two_pow_pos (8*q+h))
    omega
  refine triple_delayed_meeting (by omega) he hd h₁ (byTick_ceiling hb hh h₂) ?_
  rw [← pow_add]
  have ha := Nat.mul_le_mul_left (3^A) (show 3 ≤ w by omega)
  have ha' : 0 < (3:ℕ)^A := by positivity
  omega

end FormalDerivativeCollatz.Coupling
