import FormalDerivativeCollatz.CoupledTernaryRun

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 逐个奇步选择刚好能容纳终点的深度，保留排除平凡周期所需的第一整层。 -/
def FlexibleSection (z : ℕ) : Prop :=
  ∃ d : ℕ, 5 ≤ d ∧ z < 3^d ∧ ∀ b ≤ d, 0 < b → ∃ s, 5*s < 8*b ∧ Arrival z s b

theorem FastSection.flexible {z : ℕ} (hz : FastSection z) : FlexibleSection z := by
  classical
  obtain ⟨m,hm,hu,h⟩ := hz
  have hv := h m le_rfl hm
  rw [Nat.mod_eq_of_lt hu] at hv
  exact ⟨5*m,by omega,hu,(mem_filter.mp hv).2.2⟩

/-- 任意完整的浅层仍受同样的稀疏约束。 -/
theorem FlexibleSection.restrict {z r : ℕ} (h : FlexibleSection z) (hr : 0 < r)
    (hl : 3^(5*r) ≤ z ∨ r = 1) : z % 3^(5*r) ∈ fastResidues r := by
  classical
  obtain ⟨d,hd,hu,hv⟩ := h
  have hle : 5*r ≤ d := by
    rcases hl with hl|rfl
    · exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hl.trans_lt hu)).le
    · omega
  obtain ⟨s,_,v,hp,he,ho⟩ := hv 1 (by omega) (by decide)
  have hz : 0 < z := he ▸ shortcut_pos_iterate hp s
  have hpos : 0 < z % 3^(5*r) := by
    apply Nat.pos_of_ne_zero
    intro hc
    have hx := dvd_trans (dvd_pow_self 3 (by omega : 5*r ≠ 0)) (Nat.dvd_of_mod_eq_zero hc)
    rw [← he] at hx
    exact shortcut_unit_of_odd_step (by omega : 0 < oddSteps s v) (Nat.mod_eq_zero_of_dvd hx)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),hpos,?_⟩
  intro b hb hb'
  obtain ⟨l,hl,ha⟩ := hv b (hb.trans hle) hb'
  exact ⟨l,hl,(arrival_ternary_iff hpos hz
    (Nat.ModEq.of_dvd (pow_dvd_pow 3 hb) (Nat.mod_mod _ _))).mpr ha⟩

theorem FlexibleSection.gt_two {z : ℕ} (h : FlexibleSection z) : 2 < z :=
  (fastResidues_one_gt_two (h.restrict (by decide) (Or.inr rfl))).trans_le (Nat.mod_le _ _)

theorem FlexibleSection.mod_three {z : ℕ} (h : FlexibleSection z) : z%3 = 2 := by
  obtain ⟨d,hd,_,hv⟩ := h
  obtain ⟨s,hs,ha⟩ := hv 1 (by omega) (by decide)
  have hz : 0 < z := by
    obtain ⟨v,hp,he,_⟩ := ha
    exact he ▸ shortcut_pos_iterate hp s
  obtain ⟨u,hu,he,ho⟩ := (arrival_iff_binary hz).mp (ha.extend (show s ≤ 1 by omega))
  have ht : ∀ v : Fin 2, oddSteps 1 v.val = 1 → shortcut^[1] v.val = 2 := by decide
  have hy : shortcut^[1] u = 2 := ht ⟨u,hu⟩ ho
  rwa [he,pow_one] at hy

/-- 续接一次真实奇步，同时增加一层，严格时限和高度条件都保持。
偶步的下一项模三余一，故一定退出。 -/
theorem FlexibleSection.next_iff {z : ℕ} (h : FlexibleSection z) :
    FlexibleSection (shortcut z) ↔ z%2 = 1 := by
  have he := twice_shortcut z
  constructor
  · intro hn
    have h₁ := h.mod_three
    have h₂ := hn.mod_three
    by_contra! ho
    rw [show z%2 = 0 by omega,pow_zero,one_mul] at he
    omega
  · intro ho
    have hz := h.gt_two
    obtain ⟨d,hd,hu,hv⟩ := h
    rw [ho,pow_one] at he
    refine ⟨d+1,by omega,by rw [pow_succ]; omega,?_⟩
    rintro (_|b) hb hp
    · omega
    have hw : ∃ s, 5*s ≤ 8*b ∧ Arrival z s b := by
      cases b with
      | zero => exact ⟨0,by decide,z,by omega,rfl,rfl⟩
      | succ b =>
        obtain ⟨s,hs,ha⟩ := hv (b+1) (by omega) (by omega)
        exact ⟨s,hs.le,ha⟩
    obtain ⟨s,hs,v,hp,ht,hr⟩ := hw
    exact ⟨s+1,by omega,v,hp,by rw [iterate_succ_apply',ht],by rw [oddSteps_succ,ht,hr,ho]⟩

/-- 由入口整数的二进条件准确读出整段长度，不必反复求逆。 -/
theorem FlexibleSection.run_iff {z : ℕ} (h : FlexibleSection z) (L : ℕ) :
    (∀ t ≤ L, FlexibleSection (shortcut^[t] z)) ↔ 2^L ∣ z+1 := by
  induction L generalizing z with
  | zero => simp [h]
  | succ L ih =>
    have split : (∀ t ≤ L+1, FlexibleSection (shortcut^[t] z)) ↔
        ∀ t ≤ L, FlexibleSection (shortcut^[t] (shortcut z)) := by
      constructor
      · intro hv t ht
        rw [← iterate_succ_apply]
        exact hv _ (by omega)
      · rintro hv (_|t) ht
        · exact h
        · rw [iterate_succ_apply]
          exact hv t (by omega)
    rw [split]
    by_cases ho : z%2 = 1
    · rw [ih (h.next_iff.mpr ho)]
      have he : 2*(shortcut z+1) = 3*(z+1) := by
        have he := twice_shortcut z
        rw [ho,pow_one] at he
        omega
      constructor
      · intro hd
        have hh := Nat.mul_dvd_mul_left 2 hd
        rw [he,← pow_succ'] at hh
        exact (coprime_two_pow_three _).dvd_of_dvd_mul_left hh
      · intro hd
        have hh := dvd_mul_of_dvd_right hd 3
        rw [← he,pow_succ'] at hh
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
    · constructor
      · intro hv
        exact (ho (h.next_iff.mp (hv 0 (Nat.zero_le _)))).elim
      · intro hd
        have := dvd_trans (dvd_pow_self 2 (by omega : L+1 ≠ 0)) hd
        omega

end FormalDerivativeCollatz.Coupling
