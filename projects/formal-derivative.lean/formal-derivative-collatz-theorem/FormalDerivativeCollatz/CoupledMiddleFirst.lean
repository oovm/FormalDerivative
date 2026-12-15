import FormalDerivativeCollatz.CoupledHighMiddle

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def FineFirst (v j : ℕ) : Prop :=
  shortcut^[j] v = 1 ∧ ∀ i < j, shortcut^[i] v ≠ 1

theorem fine_first_of_hit {v : ℕ} (hv : HitsOne v) : ∃ j, FineFirst v j := by
  have h : ∃ j, ordinary^[j] v = 1 := hv
  obtain ⟨j,_,_,hh,hf⟩ := ordinary_first_hit_counts (Nat.find_spec h)
    (fun i hi => Nat.find_min h hi)
  exact ⟨j,hh,hf⟩

theorem first_power (j : ℕ) : FineFirst (2^j) j := by
  constructor
  · simpa using shortcut_even_run j 1
  intro i hi he
  have h := side_envelope (2^j) i
  rw [he,mul_one] at h
  have hd : 2^j ≤ 2^i := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hi).not_ge hd

theorem first_four_lift {u v j : ℕ} (hu : 8 < u) (ht : shortcut^[4] u = v)
    (hf : FineFirst v j) : FineFirst u (j+4) := by
  constructor
  · rw [iterate_add_apply,ht,hf.1]
  intro i hi he
  by_cases hb : i < 4
  · have h := side_envelope u i
    rw [he,mul_one] at h
    have hl : u ≤ 2^i := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    have hh : 2^i ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
  rw [hr,add_comm,iterate_add_apply,ht] at he
  exact hf.2 r (by omega) he

theorem extreme_family {j : ℕ} (hj : j%2 = 1) (hl : 3 ≤ j) :
    ∃ x, x%2 = 1 ∧ 2*(2^j) = 3*x+1 ∧
      FineFirst (8*x) (j+4) ∧ FineFirst (8*x+2) (j+4) ∧
      shortcut^[j+4] (8*x+1)+1 = 3^(j+2) ∧ oddSteps (j+4) (8*x+1) = j+3 := by
  obtain ⟨m,hm⟩ : ∃ m, j = 2*m+1 := ⟨j/2,by omega⟩
  have hmod : 2^j%3 = 2 := by
    rw [hm,pow_succ,pow_mul]
    have he : (4:ℕ)^m%3 = 1 := by rw [Nat.pow_mod]; simp
    rw [show (2:ℕ)^2 = 4 by decide,Nat.mul_mod,he]
  have hb : 2^3 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hl
  obtain ⟨x,hx⟩ : ∃ x, 2*2^j = 3*x+1 := ⟨2*2^j/3,by omega⟩
  obtain ⟨ha,hb',hc,_,_,ho⟩ := sandwich_four hx
  obtain ⟨_,_,hd,hq⟩ := joint_run (v := 2^j) (w := 1) j (by simp) (by positivity)
  have he : shortcut^[4] (8*x+1) = 9*2^j-1 := by omega
  refine ⟨x,by omega,hx,first_four_lift (by omega) ha (first_power j),
    first_four_lift (by omega) hb' (first_power j),?_,?_⟩
  · rw [iterate_add_apply,he,hd,mul_one]
  · rw [add_comm j,oddSteps_concat,ho,he,hq,add_comm]

/-- A repeated visit to one need never be inspected to find a high middle point. -/
theorem high_at_first {v d i : ℕ} (hi : FineFirst v i) (hd : 0 < d)
    (h : HighMiddle d v) :
    3^(i+2) < 2^(i/d) * (shortcut^[i] (9*v-1) + 1) := by
  obtain ⟨j,hj,hb⟩ := h
  have hij : i ≤ j := le_of_not_gt (fun hlt => hi.2 _ hlt hj)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hij
  have he : j/d ≤ i/d + r := by
    have h₁ := Nat.div_add_mod i d
    have h₂ := Nat.mod_lt i hd
    have h₃ := Nat.div_mul_le_self j d
    have h₄ := Nat.le_mul_of_pos_right r hd
    by_contra! hn
    have h₅ := Nat.mul_le_mul_right d (show i/d + r + 1 ≤ j/d by omega)
    rw [add_mul,add_mul,one_mul,mul_comm (i/d)] at h₅
    omega
  have hm := middle_envelope (shortcut^[i] (9*v-1)) r
  rw [← iterate_add_apply,add_comm r i,← hr] at hm
  apply Nat.lt_of_mul_lt_mul_left (a := 3^r)
  calc
    _ = 3^(j+2) := by rw [← pow_add,show r+(i+2) = j+2 by omega]
    _ < _ := hb
    _ ≤ 2^(i/d+r) * (shortcut^[j] (9*v-1)+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
    _ = 2^(i/d) * (2^r * (shortcut^[j] (9*v-1)+1)) := by rw [pow_add,mul_assoc]
    _ ≤ 2^(i/d) * (3^r * (shortcut^[i] (9*v-1)+1)) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end FormalDerivativeCollatz.Coupling
