import FormalDerivativeCollatz.CoupledPairShape

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- j is the start of the later two-step window. Both steps of the
    witness, including the terminal output, precede any descent. -/
def PairEarly (j : ℕ) : Prop :=
  ∀ B : ℕ, ∃ x a : ℕ → ℕ, B < x 0 ∧ (∀ t, 2^a t*x (t+1) = 3*x t+1) ∧
    (∀ t, Odd (x t)) ∧ (∀ i, 0 < i → i ≤ j+2 → x 0 < x i) ∧
    lagLevel x 0 2 < lagLevel x j 2

/-- The allowed pure slopes are sufficient, without a limit exchange:
    one positive branch word works at arbitrarily large odd inputs. -/
theorem pair_early_of_band {m s : ℕ} (hm : 0 < m)
    (hl : 4*2^s < 3*3^(m+1)) (hu : 5*3^(m+1) < 7*2^s) :
    PairEarly (m+1) := by
  have hs : m < s := by
    by_contra! hn
    have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
    rw [pow_succ] at hu
    have hp : 0 < (3:ℕ)^m := by positivity
    linarith only [ht,hp,hu]
  intro B
  obtain ⟨x,a,hx,h,ho,hr,he,hv,hw⟩ := pair_shaped_start m (s-m)
    (B+5*3^(m+1)*2^s) (by omega)
  rw [Nat.add_sub_of_le hs.le] at he
  have hn : 0 < x 0 := by omega
  have ha := pair_rise_one h ho (i := 0) (hr 1 (by decide) hm)
  have hb := prefix_input_bound h (m+1)
  rw [he] at hb
  have hc := h (m+1)
  rw [hv,show (2:ℕ)^2 = 4 by decide] at hc
  have hy : x 0 < x (m+2) := by
    have ht := Nat.mul_lt_mul_of_pos_right hl hn
    have hd := Nat.mul_le_mul_left 3 hb
    have hf := congrArg (fun v => 2^s*v) hc
    apply Nat.lt_of_mul_lt_mul_right (a := 4*2^s)
    change 2^s*(4*x (m+2)) = 2^s*(3*x (m+1)+1) at hf
    linarith only [ht,hd,hf,Nat.zero_le (2^s)]
  change 4*x (m+2) = 3*x (m+1)+1 at hc
  have hz : x 0 < x (m+1) := by omega
  have ht : x 0 < x (m+3) := by
    have ht := h (m+2)
    rw [hw,pow_one] at ht
    change 2*x (m+3) = 3*x (m+2)+1 at ht
    omega
  refine ⟨x,a,by omega,h,ho,?_,?_⟩
  · intro i hi hi'
    by_cases hi'' : i ≤ m
    · exact hr i hi hi''
    have : i = m+1 ∨ i = m+2 ∨ i = m+3 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  rw [pair_gain_test h ho,ha,hv]
  change 5*x (m+1) < 7*x 0
  have hc' := pair_prefix_cap h (m+1) (2^s) (by rw [he])
  rw [he] at hc'
  have hq := Nat.mul_le_mul_right (x 0) (show 5*3^(m+1)+1 ≤ 7*2^s from hu)
  apply Nat.lt_of_mul_lt_mul_right (a := 2^s)
  linarith only [hc',hx,hq,Nat.zero_le B,Nat.zero_le (2^s)]

/-- Exact classification of the offsets admitting arbitrarily large
    starts with an early strict gain. -/
theorem pair_early_iff_band {j : ℕ} (hj : 2 ≤ j) :
    PairEarly j ↔ ∃ s : ℕ, 4*2^s < 3*3^j ∧ 5*3^j < 7*2^s := by
  constructor
  · intro hh
    obtain ⟨x,a,hx,h,ho,hl,hg⟩ := hh (3^(j+1)*(3^(j+1)+1))
    exact ⟨_,pair_return_band h ho (by omega : 0 < j)
      (fun k hk hkj => hl k hk (by omega)) hg hx⟩
  rintro ⟨s,hl,hu⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact pair_early_of_band (by omega : 0 < m) hl hu

end FormalDerivativeCollatz.Coupling
