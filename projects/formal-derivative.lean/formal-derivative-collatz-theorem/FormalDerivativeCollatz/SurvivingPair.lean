import FormalDerivativeCollatz.PrefixNaturalDensity

/-! On a marked pair of endpoints, avoiding every later isolated
opposite point preserves the specified color. A positive measure
of surviving paths in just one cell determines the winning color. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

def survivingPaths (P : ℕ → Prop) (a : ℕ) : Set ℝ :=
  {x | x ∈ Ico (a:ℝ) (a+1) ∧ ∀ j : ℕ, ¬ IsolatedOpposite P (dyadicPrefix x j)}

variable {P : ℕ → Prop} {a : ℕ}

theorem OrbitInvariant.stable_of_surviving_pair (hP : OrbitInvariant P) (ha : 0 < a)
    (h₀ : P a) (h₁ : P (a+1)) (hs : volume (survivingPaths P a) ≠ 0) : AlmostStable P := by
  rcases hP.stableSet_zero_one with hn|h
  · exfalso
    apply hs
    refine measure_mono_null ?_ hn
    intro x hx
    have hp : 0 < x := lt_of_lt_of_le (by exact_mod_cast ha : (0:ℝ) < a) hx.1.1
    have he : dyadicPrefix x 0 = a := by
      rw [dyadicPrefix,pow_zero,one_mul,Nat.floor_eq_iff hp.le]
      exact hx.1
    rw [← he] at h₀ h₁
    exact ⟨hp,eventually_atTop.2 ⟨0,fun i hi =>
      (hP.pair_persists h₀ h₁ (fun j _ => hx.2 j) i hi).1⟩⟩
  · exact h

theorem prefix_mul_pow (x : ℝ) (i j : ℕ) :
    dyadicPrefix ((2:ℝ)^i*x) j = dyadicPrefix x (j+i) := by
  rw [dyadicPrefix,dyadicPrefix,pow_add,mul_assoc]

theorem AlmostStable.exists_surviving_pair (h : AlmostStable P) :
    ∃ a : ℕ, 0 < a ∧ P a ∧ P (a+1) ∧ volume (survivingPaths P a) ≠ 0 := by
  classical
  by_contra! hn
  have he : ∀ᵐ x : ℝ, ∀ i a : ℕ, 0 < a → P a → P (a+1) →
      (2:ℝ)^i*x ∉ survivingPaths P a := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
    by_cases hh : 0 < a ∧ P a ∧ P (a+1)
    · have hz : ∀ᵐ y : ℝ, y ∉ survivingPaths P a := by
        rw [ae_iff]
        simpa only [not_not,ofPred_mem_eq] using hn a hh.1 hh.2.1 hh.2.2
      exact (ae_mul_transfer hz (by positivity : 0 < (2:ℝ)^i)).mono fun _ hy _ _ _ => hy
    · exact Eventually.of_forall fun _ ha hp hq => (hh ⟨ha,hp,hq⟩).elim
  have hm : volume (Ico (1:ℝ) 2) ≠ 0 := by simp
  obtain ⟨x,hx,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae ((h.and (ae_prefix_neighbors P)).and he))
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hw := hs.1.2 hp (hs.1.1 hp)
  have hnr := hw.no_repeated.1
  rw [RepeatedOpposite,not_frequently] at hnr
  obtain ⟨i,hi⟩ := eventually_atTop.1 (hw.and hnr)
  let a := dyadicPrefix x i
  have h₀ : P a := (hi i le_rfl).1 _ (Nat.le_succ _) (Nat.le_succ _)
  have h₁ : P (a+1) := (hi i le_rfl).1 _ le_rfl (by unfold a; omega)
  have ha : 0 < a := by
    unfold a dyadicPrefix
    apply Nat.le_floor
    push_cast
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hx.1
  apply hs.2 i a ha h₀ h₁
  constructor
  · exact (Nat.floor_eq_iff (show 0 ≤ (2:ℝ)^i*x by positivity)).mp rfl
  · intro j
    rw [prefix_mul_pow]
    exact (hi _ (by omega : i ≤ j+i)).2

theorem OrbitInvariant.stable_iff_surviving_pair (hP : OrbitInvariant P) :
    AlmostStable P ↔ ∃ a : ℕ, 0 < a ∧ P a ∧ P (a+1) ∧ volume (survivingPaths P a) ≠ 0 :=
  ⟨AlmostStable.exists_surviving_pair,fun ⟨_,ha,h₀,h₁,hs⟩ =>
    hP.stable_of_surviving_pair ha h₀ h₁ hs⟩

theorem missesOne_density_zero_of_surviving_pair (ha : 0 < a)
    (h₀ : HitsOne a) (h₁ : HitsOne (a+1)) (hs : volume (survivingPaths HitsOne a) ≠ 0) :
    Tendsto (fun n : ℕ => bitTotal MissesOne n / n) atTop (𝓝 0) := by
  have hi : OrbitInvariant HitsOne := fun n => (hitsOne_iff_iterate n 1).symm
  apply density_zero_of_stable_opposite
  simpa only [MissesOne,not_not] using hi.stable_of_surviving_pair ha h₀ h₁ hs

end FormalDerivativeCollatz
