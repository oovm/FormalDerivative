import FormalDerivativeCollatz.CoupledOctaveRelay

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

def relaySources (y : ℕ) : List ℕ :=
  [y,y/8,y/24,y/512,3*y/16,
   y/64,y/512,y/1536,y/32768,3*y/1024,y/4096,3*y/65536]

theorem relay_parent {x y : ℕ} (h : relay x y) : x ∈ relaySources y := by
  unfold relay leg at h
  simp only [relaySources,List.mem_cons,List.not_mem_nil,or_false]
  rcases h with (h|h|h|h|h)|(h|h|h|h|h)|h|h <;> omega

open scoped Classical

/-- Preserve the lower end of a prescribed band when passing to isolated centers. -/
theorem outward_octave_count (hp : OrbitInvariant P) (L N : ℕ) :
    ((Icc L N).filter (fun x => x%2 = 1 ∧ Outward P x)).card ≤
      ((Icc L (40000*N)).filter (fun y => y%2 = 1 ∧ Octave P y)).card * 12 := by
  classical
  let S := (Icc L (40000*N)).filter (fun y => y%2 = 1 ∧ Octave P y)
  apply le_trans _ (card_biUnion_le_card_mul S (fun y => (relaySources y).toFinset) 12
    (fun y _ => List.toFinset_card_le (relaySources y)))
  apply card_le_card
  intro x hx
  obtain ⟨hb,ho,hw⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hr⟩ := outward_to_octave hp ho hw
  obtain ⟨ha,hl,hu⟩ := relay_bounds ho hy
  obtain ⟨_,_⟩ := mem_Icc.mp hb
  exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ha,hr⟩,
    List.mem_toFinset.mpr (relay_parent hy)⟩

/-- A source is recovered from the image modulo four and integer division. -/
theorem octave_outward_count (hp : OrbitInvariant P) (L N : ℕ) :
    ((Icc L N).filter (fun x => x%2 = 1 ∧ Octave P x)).card ≤
      ((Icc (4*L+1) (12*N+3)).filter (fun y => y%2 = 1 ∧ Outward P y)).card := by
  classical
  let f (x : ℕ) := if Outward P (4*x+1) then 4*x+1 else 12*x+3
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hb,ho,hr⟩ := mem_filter.mp hx
    obtain ⟨_,_⟩ := mem_Icc.mp hb
    have hw := octave_to_outward hp ho hr
    apply mem_filter.mpr
    unfold f
    split
    · exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by assumption⟩
    · exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hw.resolve_left (by assumption)⟩
  · intro a _ b _ he
    unfold f at he
    split at he <;> split at he <;> omega

theorem larger_octave (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hr : Octave P x) :
    ∃ y, 4*x < y ∧ y ≤ 600000*x ∧ y%2 = 1 ∧ Octave P y := by
  rcases octave_to_outward hp hx hr with h|h
  · have ho : (4*x+1)%2 = 1 := by omega
    obtain ⟨y,hy,hr'⟩ := outward_to_octave hp ho h
    obtain ⟨ha,_,_⟩ := relay_bounds ho hy
    exact ⟨y,by omega,by omega,ha,hr'⟩
  · have ho : (12*x+3)%2 = 1 := by omega
    obtain ⟨y,hy,hr'⟩ := outward_to_octave hp ho h
    obtain ⟨ha,_,_⟩ := relay_bounds ho hy
    exact ⟨y,by omega,by omega,ha,hr'⟩

theorem crossing_octave (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) (hr : Octave P x)
    {N : ℕ} (hn : x ≤ N) : ∃ y, N < y ∧ y ≤ 600000*N ∧ y%2 = 1 ∧ Octave P y := by
  induction N, hn using Nat.le_induction with
  | base =>
    obtain ⟨y,hy,hb,ho,h⟩ := larger_octave hp hx hr
    exact ⟨y,by omega,hb,ho,h⟩
  | succ N _ ih =>
    obtain ⟨y,hy,hb,ho,h⟩ := ih
    by_cases he : y = N+1
    · obtain ⟨z,hz,hb',ho',hw⟩ := larger_octave hp ho h
      exact ⟨z,by omega,by omega,ho',hw⟩
    · exact ⟨y,by omega,by omega,ho,h⟩

end FormalDerivativeCollatz.Coupling
