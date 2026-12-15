import FormalDerivativeCollatz.CoupledTernaryDrift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 纪录时刻的每种正奇步数都能在同一条真实历史中截取，
截取后仍满足严格的步数限制。 -/
theorem fastTimes_suffix {x n t b : ℕ} (hx : 0 < x) (ht : t ∈ fastTimes x n)
    (hb : 0 < b) (hle : b ≤ oddSteps t x) :
    ∃ i s : ℕ, t = i+s ∧ oddSteps s (shortcut^[i] x) = b ∧
      5*s < 8*b ∧ Arrival (shortcut^[t] x) s b := by
  have pick : ∃ i s : ℕ, t = i+s ∧ oddSteps i x = oddSteps t x - b := by
    rcases hle.eq_or_lt with he|hl
    · exact ⟨0, t, by omega, by simp [oddSteps, he]⟩
    obtain ⟨i, s, he, ho, _⟩ := cut_at_odd (by omega : 0 < oddSteps t x - b)
      (Nat.sub_le _ _)
    exact ⟨i, s, he, ho⟩
  obtain ⟨i,s,he,ho⟩ := pick
  have ha : oddSteps t x = oddSteps i x + oddSteps s (shortcut^[i] x) := by
    rw [he, oddSteps_concat]
  have hs := prefix_odds_le s (shortcut^[i] x)
  have hr := (mem_filter.mp ht).2 i (by omega)
  refine ⟨i, s, he, by omega, by omega, _, shortcut_pos_iterate hx i, ?_, by omega⟩
  rw [← iterate_add_apply, add_comm, ← he]

/-- 仅用终点余数检测所有浅层。每层可以独立选见证。
真实纪录时刻另有同一条历史作共同见证。 -/
noncomputable def fastResidues (r : ℕ) : Finset ℕ := by
  classical
  exact (range (3^(5*r))).filter fun z => 0 < z ∧
    ∀ b ≤ 5*r, 0 < b → ∃ s, 5*s < 8*b ∧ Arrival z s b

theorem fastResidues_card {r : ℕ} (hr : 0 < r) :
    (fastResidues r).card * 32^r ≤ 243^r * 27^r := by
  classical
  have hh : (fastResidues r).card * 2^(5*r) ≤ 3^(8*r) := by
    apply arrival_residue_bound
    · intro u hu v hv he
      have hl (w : ℕ) (hw : w ∈ fastResidues r) : w < 3^(5*r) :=
        mem_range.mp (mem_filter.mp hw).1
      change u % 3^(5*r) = v % 3^(5*r) at he
      rwa [Nat.mod_eq_of_lt (hl u hu), Nat.mod_eq_of_lt (hl v hv)] at he
    · intro z hz
      obtain ⟨s, hs, ha⟩ := (mem_filter.mp hz).2.2 (5*r) le_rfl (by omega)
      exact ha.extend (by omega)
  rw [pow_mul, pow_mul] at hh
  rw [← mul_pow]
  exact hh

theorem fastTimes_residue {x n t r : ℕ} (hx : 0 < x) (ht : t ∈ fastTimes x n)
    (hr : 0 < r) (hle : 8*r ≤ t) :
    shortcut^[t] x % 3^(5*r) ∈ fastResidues r := by
  classical
  have h := (mem_filter.mp ht).2 0 (by omega)
  rw [show oddSteps 0 x = 0 from rfl] at h
  have hp : 0 < shortcut^[t] x % 3^(5*r) := by
    apply Nat.pos_of_ne_zero
    intro he
    exact shortcut_unit_of_odd_step (by omega : 0 < oddSteps t x)
      (Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 3 (by omega : 5*r ≠ 0))
        (Nat.dvd_of_mod_eq_zero he)))
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), hp, ?_⟩
  intro b hb hb'
  obtain ⟨_,s,_,_,hs,ha⟩ := fastTimes_suffix hx ht hb' (by omega : b ≤ oddSteps t x)
  exact ⟨s, hs, (arrival_ternary_iff hp (shortcut_pos_iterate hx t)
    (Nat.ModEq.of_dvd (pow_dvd_pow 3 hb) (Nat.mod_mod _ _))).mpr ha⟩

/-- 一批时刻同时进入全部较浅的稀疏三进集合，深度允许随观察时长增长。 -/
theorem LeastMiss.ternary_visits {x : ℕ} (hx : LeastMiss x) {N R : ℕ} (hn : 0 < N) :
    ∃ A : Finset ℕ, A ⊆ range (43*N+1) ∧ N < 3*A.card + 24*R ∧
      ∀ t ∈ A, ∀ r ≤ R, 0 < r → shortcut^[t] x % 3^(5*r) ∈ fastResidues r := by
  let A := fastTimes x (43*N) \ range (8*R)
  have ha : A ⊆ fastTimes x (43*N) := sdiff_subset
  refine ⟨A, ha.trans (filter_subset _ _), ?_, ?_⟩
  · have h : fastTimes x (43*N) ⊆ A ∪ range (8*R) := by
      intro t ht
      exact mem_union.mpr (or_iff_not_imp_right.mpr fun he => mem_sdiff.mpr ⟨ht, he⟩)
    have hc := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at hc
    have := hx.frequent_fastTimes hn
    omega
  · intro t ht r hr hp
    have hh := (mem_sdiff.mp ht).2
    rw [mem_range] at hh
    exact fastTimes_residue hx.pos (ha ht) hp (by omega)

end FormalDerivativeCollatz.Coupling
