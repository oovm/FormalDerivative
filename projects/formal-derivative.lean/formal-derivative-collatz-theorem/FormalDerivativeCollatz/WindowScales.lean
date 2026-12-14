import FormalDerivativeCollatz.OddMass

/-! On most dyadic scales the window count is comparable to the whole
invariant set. Each exceptional scale requires a jump in its logarithm. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {P : ℕ → Prop}

theorem window_mono {m M N : ℕ} (hle : M ≤ N) :
    windows P m M ⊆ windows P m N := by
  intro n hn
  obtain ⟨hp,hq,hr⟩ := mem_windows.mp hn
  exact mem_windows.mpr ⟨hp,hq.trans hle,hr⟩

theorem odd_window_mono {m M N : ℕ} (hle : M ≤ N) :
    (oddWindows P m M).card ≤ (oddWindows P m N).card := by
  exact card_le_card (filter_subset_filter _ (window_mono hle))

theorem single_window_bound (P : ℕ → Prop) (N : ℕ) :
    (windows P 0 N).card ≤ N := by
  have h : windows P 0 N ⊆ Icc 1 N := fun _ hn =>
    mem_Icc.mpr ⟨(mem_single_window.mp hn).1,(mem_single_window.mp hn).2.1⟩
  simpa using card_le_card h

/-- Even the count at the *lower* endpoint is compared with the full
mass at the *upper* endpoint of the dyadic interval. -/
noncomputable def thinScales (P : ℕ → Prop) (m R a n : ℕ) : Finset ℕ :=
  (range n).filter fun i =>
    R * (oddWindows P m (2^(a+i))).card < (windows P 0 (2^(a+i+1))).card

private theorem jump_sum (f : ℕ → ℕ) (s u n : ℕ) (hf : Monotone f)
    (hb : ∀ i, f i ≤ s+i) :
    ∑ i ∈ range n, (f (i+u) - f i) ≤ u*(s+n+u) := by
  have ha : (∑ i ∈ range n, (f (i+u) - f i)) + ∑ i ∈ range n, f i =
      ∑ i ∈ range n, f (u+i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [Nat.sub_add_cancel (hf (by omega)),add_comm i u])
  have ht := sum_range_add f n u
  have ht' := sum_range_add f u n
  rw [add_comm u n] at ht'
  have hl : (∑ i ∈ range u, f (n+i)) ≤ u*(s+n+u) := by
    calc
      _ ≤ ∑ _i ∈ range u, (s+n+u) := sum_le_sum fun i hi =>
        (hb _).trans (by have := mem_range.mp hi; omega)
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  omega

theorem invariant_thin_scales (m : ℕ) :
    ∃ K L : ℕ, 1 < K ∧ 0 < L ∧ ∀ (P : ℕ → Prop), OrbitInvariant P →
      ∀ s : ℕ, 0 < (windows P 0 (2^s)).card → ∀ t n : ℕ,
        t * (thinScales P m (2^t*L) (s+K) n).card ≤ (K+1)*(s+n+(K+1)) := by
  obtain ⟨K,L,hK,hL,h⟩ := invariant_window_transfer m
  refine ⟨K,L,hK,hL,fun P hP s hpos t n => ?_⟩
  let A := fun i : ℕ => (windows P 0 (2^(s+i))).card
  let f := fun i : ℕ => Nat.log 2 (A i)
  have hm : Monotone A := fun i j hij => card_le_card
    (window_mono (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hij s)))
  have hp (i : ℕ) : 0 < A i := (show 0 < A 0 by simpa [A] using hpos).trans_le (hm (by omega))
  have hf : Monotone f := fun _ _ hle => Nat.log_mono_right (hm hle)
  have hb (i : ℕ) : f i ≤ s+i := by
    have hh := Nat.log_mono_right (b := 2) (single_window_bound P (2^(s+i)))
    rw [Nat.log_pow (by decide)] at hh
    exact hh
  let E := thinScales P m (2^t*L) (s+K) n
  have hj (i : ℕ) (hi : i ∈ E) : t ≤ f (i+(K+1)) - f i := by
    have he := (mem_filter.mp hi).2
    have hle : K*2^(s+i) ≤ 2^(s+K+i) := by
      rw [show s+K+i = K+(s+i) by omega,pow_add 2 K (s+i)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1 < 2)).le
    have htr := (h P hP (2^(s+i))).trans (Nat.mul_le_mul_left _ (odd_window_mono hle))
    have hpower : 2^(t+f i) ≤ A (i+(K+1)) := by
      rw [pow_add]
      apply (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (hp i).ne')).trans
      apply (Nat.mul_le_mul_left _ htr).trans
      rw [← mul_assoc]
      unfold A
      rw [show s+(i+(K+1)) = s+K+i+1 by omega]
      exact he.le
    exact Nat.le_sub_of_add_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hpower)
  calc
    _ = ∑ _i ∈ E, t := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ E, (f (i+(K+1)) - f i) := sum_le_sum hj
    _ ≤ ∑ i ∈ range n, (f (i+(K+1)) - f i) := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := jump_sum f s (K+1) n hf hb

end FormalDerivativeCollatz
