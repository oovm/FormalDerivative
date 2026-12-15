import FormalDerivativeCollatz.CoupledTernaryTargets

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 同一个整数集合。取容纳 z 的最小正深度即可检验成员资格。 -/
def FastSection (z : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ z < 3^(5*m) ∧ ∀ r ≤ m, 0 < r → z % 3^(5*r) ∈ fastResidues r

noncomputable def sectionInterval (a L : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+L)).filter FastSection

theorem FastSection.residue {r z : ℕ} (hz : FastSection z) (hr : 0 < r)
    (hl : 3^(5*r) ≤ z) : z % 3^(5*r) ∈ fastResidues r := by
  obtain ⟨m, _, hu, hs⟩ := hz
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hl.trans_lt hu)
  exact hs r (by omega) hr

/-- 对任意平移的区间都成立。低于模数的部分单独计数，
其余部分按相对区间起点的商和绝对三进余数计数。 -/
theorem sectionInterval_card (a L : ℕ) {r : ℕ} (hr : 0 < r) :
    (sectionInterval a L).card ≤ 3^(5*r) + (L / 3^(5*r)+1)*(fastResidues r).card := by
  classical
  let Q := 3^(5*r)
  have hQ : 0 < Q := by unfold Q; positivity
  let U := (sectionInterval a L).filter fun z => Q ≤ z
  have hs : sectionInterval a L ⊆ range Q ∪ U := by
    intro z hz
    rcases lt_or_ge z Q with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have data (z : ℕ) (hz : z ∈ U) : a ≤ z ∧ z < a+L ∧ z % Q ∈ fastResidues r := by
    obtain ⟨hv, hl⟩ := mem_filter.mp hz
    obtain ⟨hi, hp⟩ := mem_filter.mp hv
    exact ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2, hp.residue hr hl⟩
  have hu : U.card ≤ (range (L/Q+1) ×ˢ fastResidues r).card := by
    apply card_le_card_of_injOn (fun z => ((z-a)/Q,z%Q))
    · intro z hz
      obtain ⟨_, hl, hh⟩ := data z hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (show z-a ≤ L by omega))), hh⟩
    · intro y hy z hz he
      obtain ⟨hd,h⟩ := Prod.mk.inj he
      have heq : y ≡ z [MOD Q] := h
      have h1 := (data y hy).1
      have h2 := (data z hz).1
      have e := Nat.div_add_mod (y-a) Q
      rw [hd] at e
      have := Nat.div_add_mod (z-a) Q
      have := Nat.mod_lt (y-a) hQ
      have := Nat.mod_lt (z-a) hQ
      rcases lt_trichotomy y z with hh|hh|hh
      · have := heq.add_le_of_lt hh; omega
      · exact hh
      · have := heq.symm.add_le_of_lt hh; omega
  rw [card_product,card_range] at hu
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hc
  exact hc.trans (Nat.add_le_add_left hu _)

/-- 长度充分大时，区间内占比至多为 3(27/32)^r，起点完全任意。 -/
theorem sectionInterval_uniform (a : ℕ) {r L : ℕ} (hr : 0 < r) (hl : 243^r*32^r ≤ L) :
    (sectionInterval a L).card * 32^r ≤ 3*L*27^r := by
  have hb := sectionInterval_card a L hr
  rw [pow_mul, show 3^5 = 243 by decide] at hb
  have hq : 243^r ≤ L := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 32^r)).trans hl
  have hd : (L / 243^r+1)*243^r ≤ 2*L := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hq
  calc
    _ ≤ (243^r+(L / 243^r+1)*(fastResidues r).card)*32^r := Nat.mul_le_mul_right _ hb
    _ = 243^r*32^r + (L / 243^r+1)*((fastResidues r).card*32^r) := by ring
    _ ≤ L*27^r + (L / 243^r+1)*(243^r*27^r) :=
      Nat.add_le_add (hl.trans (Nat.le_mul_of_pos_right _ (by positivity)))
        (Nat.mul_le_mul_left _ (fastResidues_card hr))
    _ = L*27^r + ((L / 243^r+1)*243^r)*27^r := by ring
    _ ≤ L*27^r + (2*L)*27^r := Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _
    _ = _ := by ring

end FormalDerivativeCollatz.Coupling
