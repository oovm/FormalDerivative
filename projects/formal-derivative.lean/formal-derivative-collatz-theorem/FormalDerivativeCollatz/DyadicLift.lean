import FormalDerivativeCollatz.DyadicSection
import FormalDerivativeCollatz.Realization

/-! Every odd low-bit pattern occurs in the section with at most
floor(log₂ r) + 2 extra bits. This rules out a bounded prefix test. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem near_base_mem {r d k : ℕ} (hr : 0 < r) (hd : d < 2^r) (ho : Odd d)
    (hk : r+Nat.log 2 r ≤ k) (hu : k ≤ r+Nat.log 2 r+1) (ht : (d+2^k)%3 ≠ 0) :
    DyadicSection (d+2^k) := by
  have hkr : r ≤ k := by omega
  have hlt : d < 2^k := hd.trans_le (Nat.pow_le_pow_right (by decide) hkr)
  have hlog : Nat.log 2 (d+2^k) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have he : Even (2^k) := (show Even 2 by decide).pow_of_ne_zero (by omega)
  refine ⟨ho.add_even he,ht,fun q _ hq hq' => ?_⟩
  have hp := hq.pos
  have hqk : q ≤ k := by
    rw [← hlog]
    exact Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hq')
  have hb : q ≤ 3*2^(Nat.log 2 r) := by
    have := Nat.lt_two_pow_self (n := Nat.log 2 r)
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    rw [pow_succ] at hh
    omega
  rw [dyadicBase,hlog,Nat.add_sub_cancel]
  calc
    _ < q*2^r := Nat.mul_lt_mul_of_pos_left hd hp
    _ ≤ 3*2^(Nat.log 2 r)*2^r := Nat.mul_le_mul_right _ hb
    _ = 3*2^(r+Nat.log 2 r) := by rw [pow_add]; ac_rfl
    _ ≤ 12*2^k := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) hk)

theorem dyadic_section_lift {r d : ℕ} (hr : 0 < r) (hd : d < 2^r) (ho : Odd d) :
    ∃ k, r+Nat.log 2 r ≤ k ∧ k ≤ r+Nat.log 2 r+1 ∧ DyadicSection (d+2^k) := by
  let u := r+Nat.log 2 r
  by_cases he : (d+2^u)%3 ≠ 0
  · exact ⟨u,le_rfl,Nat.le_succ _,near_base_mem hr hd ho le_rfl (Nat.le_succ _) he⟩
  · have hn : ¬ 3 ∣ 2^u := by
      intro hh
      have h1 := (coprime_two_pow_three u).symm
      have := h1.eq_one_of_dvd hh
      omega
    refine ⟨u+1,Nat.le_succ _,le_rfl,near_base_mem hr hd ho (Nat.le_succ _) le_rfl ?_⟩
    rw [pow_succ]
    exact fun h => hn (Nat.dvd_of_mod_eq_zero (by omega))

theorem dyadic_section_residue {r d : ℕ} (hr : 0 < r) (hd : d < 2^r) (ho : Odd d) :
    ∃ n, DyadicSection n ∧ n ≡ d [MOD 2^r] ∧ 2^r ≤ n ∧ n < 2^(r+Nat.log 2 r+2) := by
  obtain ⟨k,hl,hu,hs⟩ := dyadic_section_lift hr hd ho
  have hkr : r ≤ k := by omega
  have hb : 2^r ≤ 2^k := Nat.pow_le_pow_right (by decide) hkr
  refine ⟨d+2^k,hs,?_,by omega,?_⟩
  · obtain ⟨t,ht⟩ := pow_dvd_pow (2:ℕ) hkr
    rw [ht]
    exact Nat.add_mul_mod_self_left d (2^r) t
  · refine lt_of_lt_of_le (b := 2^(k+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega

theorem dyadic_section_word {w : List ℕ} (hne : w ≠ []) (hp : ∀ a ∈ w, 0 < a) :
    ∃ n, DyadicSection n ∧ Realizes w n ∧ 2^(w.sum+1) ≤ n ∧
      n < 2^(w.sum+1+Nat.log 2 (w.sum+1)+2) := by
  obtain ⟨d,hd,ho,hc⟩ := realizes_class hne hp
  obtain ⟨n,hs,he,hl,hu⟩ := dyadic_section_residue (Nat.succ_pos _) hd ho
  exact ⟨n,hs,(hc n).mpr he,hl,hu⟩

theorem dyadic_section_long_growth (t : ℕ) (ht : 0 < t) :
    ∃ n, DyadicSection n ∧ Realizes (List.replicate t 1) n ∧
      2^(t+1) ≤ n ∧ n < 2^(t+1+Nat.log 2 (t+1)+2) := by
  have hn : List.replicate t 1 ≠ ([] : List ℕ) := by simp [ht.ne']
  have hp : ∀ a ∈ List.replicate t (1:ℕ), 0 < a := by
    intro a ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    decide
  simpa using dyadic_section_word hn hp

end FormalDerivativeCollatz
