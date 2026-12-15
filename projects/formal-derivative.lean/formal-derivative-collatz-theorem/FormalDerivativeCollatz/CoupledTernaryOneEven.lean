import FormalDerivativeCollatz.CoupledTernaryFrequency

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 两段全奇历史之间恰插一个偶步。切口前的奇步数是 j，之后是 k。 -/
theorem one_even_arrival {z M k j : ℕ} (hk : 0 < k) (hz : z+1 = 3^k*M)
    (hd : 3^j ∣ 2^(k+1)*M-1) (hp : 0 < M) :
    Arrival z (j+k+1) (j+k) := by
  let u := 2^k*M-1
  have h2 : 2 ≤ 2^k*M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (Nat.le_mul_of_pos_right _ hp)
  have hu : u+1 = 2^k*M := by unfold u; omega
  obtain ⟨he,ho⟩ := shifted_odd_run k hu
  have he' : shortcut^[k] u = z := by omega
  have ha : Arrival (2*u) j j := by
    cases j with
    | zero => exact ⟨2*u, by omega, rfl, rfl⟩
    | succ j =>
      rw [pow_succ' 2 k, mul_assoc, show 2*(2^k*M)-1 = 2*u+1 by omega] at hd
      obtain ⟨v,hv,hr,ht⟩ := (all_odd_source_iff j (2*u)).mpr hd
      exact ⟨v,hv,ht,hr⟩
  obtain ⟨v,hv,ht,hr⟩ := ha
  have hstep : shortcut (2*u) = u := by simp [shortcut]
  refine ⟨v,hv,?_,?_⟩
  · rw [show j+k+1 = k+(j+1) by omega, iterate_add_apply,
      iterate_succ_apply',ht,hstep,he']
  · rw [show j+k+1 = j+1+k by omega, oddSteps_concat, iterate_succ_apply',
      ht,hstep,ho,oddSteps_succ,hr,ht]
    simp

/-- 只需一次偶步的历史已满足所有浅层时限。唯一单独检验的是最后一个奇步。 -/
theorem one_even_section {z M k j : ℕ} (hk : 0 < k) (hz : z+1 = 3^k*M)
    (hd : 3^j ∣ 2^(k+1)*M-1) (hp : 0 < M) (hl : 3^4*M < 3^j) :
    FastSection z := by
  classical
  let m := (k+j)/5
  have hj : 4 < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.le_mul_of_pos_right _ hp).trans_lt hl)
  have h3 : 3 ∣ z+1 := hz ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 hk.ne') _
  have hu : 0 < z := by omega
  refine ⟨m, by unfold m; omega, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 3^4)
    calc
      _ < 3^4*(z+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      _ = 3^k*(3^4*M) := by rw [hz]; ring
      _ < 3^k*3^j := Nat.mul_lt_mul_of_pos_left hl (by positivity)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  · intro r hr hr'
    have hpos : 0 < z % 3^(5*r) := by
      apply Nat.pos_of_ne_zero
      intro he
      have := dvd_trans (dvd_pow_self 3 (by omega : 5*r ≠ 0)) (Nat.dvd_of_mod_eq_zero he)
      omega
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), hpos, ?_⟩
    intro b hb hb'
    have pick : ∃ s, 5*s < 8*b ∧ Arrival z s b := by
      by_cases h : b = 1
      · subst b
        obtain ⟨v,hv,ho,he⟩ := (all_odd_source_iff 0 z).mpr (by simpa using h3)
        exact ⟨1,by decide,v,hv,he,ho⟩
      · obtain ⟨s,hs,ha⟩ := (one_even_arrival hk hz hd hp).trim
          (show b ≤ j+k by unfold m at hr; omega)
        exact ⟨s,by omega,ha⟩
    obtain ⟨s,hs,ha⟩ := pick
    exact ⟨s,hs,(arrival_ternary_iff hpos hu
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 hb) (Nat.mod_mod _ _))).mpr ha⟩

end FormalDerivativeCollatz.Coupling
