import FormalDerivativeCollatz.SlopeGlide

/-! Compare the two lower envelopes on the same time axis. All logarithms
are natural. Attainment is part of the definition; it is obtained from
escape, not from an arbitrary choice of an infinite branch word. -/

namespace FormalDerivativeCollatz

open Filter Function Finset Real
set_option autoImplicit false
set_option maxHeartbeats 800000

def TailFloor (f m : ℕ → ℝ) : Prop :=
  ∀ i, (∃ j ≥ i, m i = f j) ∧ ∀ j ≥ i, m i ≤ f j

variable {f g m d : ℕ → ℝ}

theorem TailFloor.mono (h : TailFloor f m) : Monotone m := by
  intro i j hij
  obtain ⟨k,hk,he⟩ := (h j).1
  exact ((h i).2 k (hij.trans hk)).trans_eq he.symm

theorem TailFloor.active (h : TailFloor f m) {i : ℕ} (hi : m i < m (i+1)) :
    m i = f i := by
  obtain ⟨j,hj,he⟩ := (h i).1
  rcases hj.eq_or_lt with rfl|hlt
  · exact he
  · exact (hi.not_ge (((h (i+1)).2 j hlt).trans_eq he.symm)).elim

theorem TailFloor.gap_lower (hm : TailFloor f m) (hd : TailFloor g d)
    (hfg : Monotone (fun i => f i - g i)) (i : ℕ) : f i - g i ≤ m i - d i := by
  obtain ⟨j,hj,he⟩ := (hm i).1
  exact (hfg hj).trans (sub_le_sub he.ge ((hd i).2 _ hj))

theorem TailFloor.gap_mono (hm : TailFloor f m) (hd : TailFloor g d)
    (hfg : Monotone (fun i => f i - g i)) :
    Monotone (fun i => m i - d i) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases (hd.mono (Nat.le_succ i)).eq_or_lt with he|hlt
  · exact sub_le_sub (hm.mono (Nat.le_succ i)) he.ge
  · rw [hd.active hlt]
    exact (sub_le_sub ((hm i).2 i le_rfl) (le_refl (g i))).trans
      ((hfg (Nat.le_succ i)).trans (hm.gap_lower hd hfg (i+1)))

theorem TailFloor.gap_control (hm : TailFloor f m) (hd : TailFloor g d)
    (hfg : Monotone (fun i => f i - g i)) (i j : ℕ) (hij : i ≤ j) :
    ∃ k ≥ j, 0 ≤ (m j - m i) - (d j - d i) ∧
      (m j - m i) - (d j - d i) ≤ (f k - g k) - (f i - g i) := by
  obtain ⟨k,hk,he⟩ := (hd j).1
  have ht : m j - d j ≤ f k - g k := sub_le_sub ((hm j).2 k hk) he.ge
  have hl : m i - d i ≤ m j - d j := hm.gap_mono hd hfg hij
  exact ⟨k,hk,by linarith,by linarith [hm.gap_lower hd hfg i]⟩

theorem log_floor_exists {v : ℕ → ℝ} (hv : ∀ i, 0 < v i)
    (ht : Tendsto v atTop atTop) :
    ∃ m, TailFloor (fun i => log (v i)) m ∧ Tendsto m atTop atTop := by
  have hh : ∀ i : ℕ, ∃ j ≥ i, ∀ k ≥ i, v j ≤ v k := by
    rw [← Nat.cofinite_eq_atTop] at ht
    intro i
    exact ht.exists_within_forall_le (s := Set.Ici i) Set.nonempty_Ici
  choose t hti hmin using hh
  refine ⟨fun i => log (v (t i)),fun i => ⟨⟨t i,hti i,rfl⟩,
    fun k hk => log_le_log (hv _) (hmin i k hk)⟩,?_⟩
  exact (Real.tendsto_log_atTop.comp ht).comp (tendsto_atTop_mono hti tendsto_id)

variable {x a : ℕ → ℕ}

noncomputable def oddLog (x : ℕ → ℕ) (i : ℕ) : ℝ := log (x i)
noncomputable def slopeLog (a : ℕ → ℕ) (i : ℕ) : ℝ := log (prefixSlope a i)

theorem escape_log_floors (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    ∃ m d, TailFloor (oddLog x) m ∧ TailFloor (slopeLog a) d ∧
      Tendsto m atTop atTop ∧ Tendsto d atTop atTop := by
  have hp (i : ℕ) : (0:ℝ) < x i := by
    have := Nat.odd_iff.mp (ho i)
    exact_mod_cast (show 0 < x i by omega)
  obtain ⟨m,hm,ht⟩ := log_floor_exists hp (tendsto_natCast_atTop_atTop.comp hi.nat_tendsto_atTop)
  obtain ⟨d,hd,hu⟩ := log_floor_exists (prefixSlope_pos a)
    ((injective_iff_slope_tendsto h ho).mp hi)
  exact ⟨m,d,hm,hd,ht,hu⟩

theorem addition_log_step (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (i : ℕ) :
    let e := fun j => oddLog x j - slopeLog a j
    e (i+1) - e i = log (1 + 1/(3*(x i:ℝ))) := by
  have hp (k : ℕ) : (0:ℝ) < x k := by
    have := Nat.odd_iff.mp (ho k)
    exact_mod_cast (show 0 < x k by omega)
  have hi := hp i
  have hs := prefixSlope_pos a i
  have he : (2:ℝ)^a i*x (i+1) = (3*(x i:ℝ))*(1+1/(3*(x i:ℝ))) := by
    rw [show (2:ℝ)^a i*x (i+1) = 3*(x i:ℝ)+1 by exact_mod_cast h i]
    field_simp
  have he' := congrArg log he
  have hj := hp (i+1)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at he'
  dsimp only [oddLog,slopeLog]
  rw [prefixSlope_succ]
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  linarith

theorem addition_log_mono (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) : Monotone (fun i => oddLog x i - slopeLog a i) := by
  apply monotone_nat_of_le_succ
  intro i
  apply sub_nonneg.mp
  rw [addition_log_step h ho i]
  exact log_nonneg (by simp)

end FormalDerivativeCollatz
