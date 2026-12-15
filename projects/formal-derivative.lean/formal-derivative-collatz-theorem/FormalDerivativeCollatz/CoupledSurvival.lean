import FormalDerivativeCollatz.CoupledMaximum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Topology
noncomputable section

/-- Fraction of binary continuations which have not coalesced at depth k. -/
def survival : ℕ → Gap → ℝ
  | 0, s => if s = (0,0) then 0 else 1
  | k+1, s => (survival k (left s) + survival k (right s))/2

theorem survival_zero (k : ℕ) : survival k (0,0) = 0 := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
    rw [survival,show left (0,0) = (0,0) by decide,
      show right (0,0) = (0,0) by decide, ih]
    norm_num

theorem survival_bounds (k : ℕ) (s : Gap) : survival k s ∈ Set.Icc (0:ℝ) 1 := by
  induction k generalizing s with
  | zero => simp only [survival]; split <;> simp
  | succ k ih =>
    obtain ⟨hl,hu⟩ := ih (left s)
    obtain ⟨hl',hu'⟩ := ih (right s)
    rw [survival]
    constructor <;> linarith

theorem survival_antitone (s : Gap) : Antitone (fun k => survival k s) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing s with
  | zero =>
    by_cases he : s = (0,0)
    · subst s; simp [survival_zero]
    · change survival 1 s ≤ survival 0 s
      change survival 1 s ≤ (if s = (0,0) then 0 else 1)
      rw [ite_eq_right he]
      exact (survival_bounds 1 s).2
  | succ k ih =>
    change survival (k+1+1) s ≤ survival (k+1) s
    change (survival (k+1) (left s) + survival (k+1) (right s))/2 ≤
      (survival k (left s) + survival k (right s))/2
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem survival_tendsto_zero (s : Gap) :
    Tendsto (fun k => survival k s) atTop (𝓝 0) := by
  let h := fun t : Gap => ⨅ k, survival k t
  have ht (t : Gap) : Tendsto (fun k => survival k t) atTop (𝓝 (h t)) :=
    tendsto_atTop_ciInf (survival_antitone t)
      ⟨0,by rintro _ ⟨k,rfl⟩; exact (survival_bounds k t).1⟩
  have hn (t : Gap) : 0 ≤ h t :=
    ge_of_tendsto (ht t) (Eventually.of_forall fun k => (survival_bounds k t).1)
  have hu (t : Gap) : h t ≤ 1 :=
    le_of_tendsto (ht t) (Eventually.of_forall fun k => (survival_bounds k t).2)
  have hz : h (0,0) = 0 := by simp [h,survival_zero]
  have hav (t : Gap) : h (left t) + h (right t) = 2 * h t := by
    have hstep : Tendsto (fun k => survival (k+1) t) atTop (𝓝 (h t)) :=
      (ht t).comp (tendsto_add_atTop_nat 1)
    have hh : h t = (h (left t) + h (right t))/2 :=
      tendsto_nhds_unique hstep (by
        simp only [survival]
        exact ((ht (left t)).add (ht (right t))).div_const 2)
    linarith
  exact (harmonic_zero h hn hu hz hav s) ▸ ht s

end

end FormalDerivativeCollatz.Coupling
