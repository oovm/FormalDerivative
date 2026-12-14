import FormalDerivativeCollatz.TreeException

/-! Synchronized preimages do not provide independent tests of descent.
All of them have the same future minimum, and their power exceptions
form a lower set in the starting height. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem orbit_value_exists (n : ℕ) : ∃ m : ℕ, ∃ j : ℕ, ordinary^[j] n = m :=
  ⟨n,0,rfl⟩

noncomputable def orbitBottom (n : ℕ) : ℕ := by
  classical
  exact Nat.find (orbit_value_exists n)

theorem orbitBottom_spec (n : ℕ) :
    (∃ j : ℕ, ordinary^[j] n = orbitBottom n) ∧ ∀ j : ℕ, orbitBottom n ≤ ordinary^[j] n := by
  classical
  exact ⟨Nat.find_spec (orbit_value_exists n),fun j =>
    Nat.find_min' (orbit_value_exists n) ⟨j,rfl⟩⟩

variable {n y r s : ℕ}

theorem PreimageInterval.same_bottom (h : PreimageInterval y r s n) :
    orbitBottom n = orbitBottom y := by
  obtain ⟨⟨j,hj⟩,hn⟩ := orbitBottom_spec n
  obtain ⟨⟨k,hk⟩,hy⟩ := orbitBottom_spec y
  apply le_antisymm
  · have hh := hn (k+(s+r))
    rwa [iterate_add_apply,h.endpoint,hk] at hh
  · exact (h.full_floor hy j).trans_eq hj

theorem PreimageInterval.power_miss_iff (h : PreimageInterval y r s n) (θ : ℝ) :
    PowerMiss θ n ↔ (n:ℝ)^θ < orbitBottom y := by
  rw [← h.same_bottom]
  obtain ⟨⟨k,hk⟩,hb⟩ := orbitBottom_spec n
  constructor
  · intro hm
    rw [← hk]
    exact hm.2 k
  · intro hl
    exact ⟨by have := Nat.odd_iff.mp h.odd; omega,
      fun j => hl.trans_le (by exact_mod_cast hb j)⟩

theorem preimage_family_threshold {S : Finset ℕ} (hs : S.Nonempty)
    (hp : ∀ n ∈ S, ∃ s, PreimageInterval y r s n) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∀ n ∈ S, PowerMiss θ n) ↔ ((S.max' hs:ℕ):ℝ)^θ < orbitBottom y := by
  constructor
  · intro h
    obtain ⟨_,hm⟩ := hp _ (S.max'_mem hs)
    exact (hm.power_miss_iff θ).mp (h _ (S.max'_mem hs))
  · intro he n hn
    obtain ⟨_,hm⟩ := hp n hn
    apply (hm.power_miss_iff θ).mpr
    exact lt_of_le_of_lt (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (le_max' S n hn)) hθ) he

theorem escape_section_miss_count {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (hi : Injective x)
    {q : ℕ} (hd : RotationDenominator q) (hq : 256 ≤ q)
    (hr : 256*r ≤ q) (hx : x 0 < treeFloor q r) :
    2^r ≤ (powerMisses DyadicSection (4/5) (2*9^q)).card := by
  classical
  obtain ⟨t,S,hc,hs⟩ := escape_dyadic_exception_tree h ho hi hd hq hr hx
  apply hc.symm.trans_le
  apply card_le_card
  intro n hn
  obtain ⟨hp,_,hu,_,hm,_⟩ := hs n hn
  exact mem_filter.mpr ⟨mem_range.mpr hu,hp,hm⟩

def SparsePowerScales : Prop :=
  ∀ B : ℕ, ∃ q > B, RotationDenominator q ∧
    (powerMisses DyadicSection (4/5) (2*9^q)).card < 2^(q/256)

theorem no_escape_of_sparse_power_scales (hc : SparsePowerScales) : NoSummableEscape := by
  intro x a h ho hs
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  obtain ⟨q,hq,hd,he⟩ := hc (max 256 (x 0))
  have hx : x 0 < treeFloor q (q/256) :=
    (show x 0 < 8*q by omega).trans_le (tree_floor_large (by omega : 256 ≤ q) _).2
  exact he.not_ge (escape_section_miss_count h ho hi hd (by omega) (by omega) hx)

theorem collatz_iff_sparse_power_scales_and_cycles :
    IntegerCollatz ↔ SparsePowerScales ∧ OnlyUnitCycle := by
  classical
  constructor
  · intro hall
    refine ⟨fun B => ?_,(integerCollatz_iff_escape_and_cycles.mp hall).2⟩
    obtain ⟨q,hq,hd⟩ := rotation_denominators_unbounded B
    have he : powerMisses DyadicSection (4/5) (2*9^q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hm : PowerMiss (4/5) n := (mem_filter.mp
        (show n ∈ (range (2*9^q)).filter (fun n => DyadicSection n ∧ PowerMiss (4/5) n)
          from hn)).2.2
      obtain ⟨j,hj⟩ := hall n hm.1
      have hl := hm.2 j
      rw [hj,Nat.cast_one] at hl
      exact hl.not_ge (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hm.1)) (by norm_num))
    exact ⟨q,hq,hd,by rw [he,card_empty]; positivity⟩
  · rintro ⟨hs,hc⟩
    exact integerCollatz_iff_escape_and_cycles.mpr ⟨no_escape_of_sparse_power_scales hs,hc⟩

end FormalDerivativeCollatz
