import FormalDerivativeCollatz.CoupledNetFloor
import FormalDerivativeCollatz.CoupledLagMesh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {d : ℕ}

/-- Telescope all positions at one lag. The no-tie condition is supplied
    by injectivity of the actual odd orbit, not by a generic rotation. -/
theorem net_lag_floor (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Injective x) (hd : 0 < d) (b m : ℕ) :
    netLag x b m d = ⌊lagLevel x b d⌋ - ⌊lagLevel x (b+m) d⌋ := by
  induction m with
  | zero => simp [netLag]
  | succ m ih =>
    unfold netLag at *
    rw [sum_range_succ,ih,net_step_floor h ho (window_no_tie h ho hi hd _)
      (window_no_tie h ho hi hd _),← add_assoc]
    ring

theorem net_lag_zero (x : ℕ → ℕ) (b m : ℕ) : netLag x b m 0 = 0 := by
  simp [netLag,netStep]

/-- The error of the first window eventually exceeds that of every
    positive translate, with a margin independent of the translation. -/
theorem net_lag_margin (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Injective x) (b : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ m : ℕ, 0 < m →
      lagLevel x (b+m) d + lagError (x b)/2 < lagLevel x b d := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hs := lag_error_summable h ho hi
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((lag_tail_zero hs).eventually
    (gt_mem_nhds (half_pos (lag_error_pos (hp b)))))
  refine ⟨D+1,by omega,?_⟩
  intro d hd m hm
  have ht : lagTail x (b+d) < lagError (x b)/2 := hD _ (by omega)
  rw [lag_tail_level,lag_tail_level]
  linarith only [ht,lag_tail_step x b,lag_tail_nonneg hp hs (b+m+d),
    (lag_tail_decreases hp).antitone (show b+1 ≤ b+m by omega)]

/-- In every sufficiently late block of q consecutive lags, one lag
    gives a positive surplus for *every* nonempty observation length. -/
theorem net_lag_blocks (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Injective x) (b : ℕ) :
    ∃ D q : ℕ, 0 < D ∧ 0 < q ∧
      (∀ d ≥ D, ∀ m : ℕ, 0 < m → 0 ≤ netLag x b m d) ∧
      ∀ l ≥ D, ∃ d ∈ Ico l (l+q), ∀ m : ℕ, 0 < m → 1 ≤ netLag x b m d := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have hs := lag_error_summable h ho hi
  have he := lag_error_pos (hp b)
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((lag_tail_zero hs).eventually
    (gt_mem_nhds (half_pos he)))
  obtain ⟨B,hB⟩ := exists_nat_gt (8/lagError (x b))
  obtain ⟨q,hq,hq'⟩ := rotation_denominators_unbounded B
  have hw : 8/(q:ℝ) < lagError (x b) := by
    rw [div_lt_iff₀ (by exact_mod_cast hq'.pos : (0:ℝ) < q),mul_comm]
    exact (div_lt_iff₀ he).mp (hB.trans (by exact_mod_cast hq))
  obtain ⟨A,hA,ha⟩ := net_lag_margin h ho hi b
  refine ⟨A+D,q,by omega,hq'.pos,?_,?_⟩
  · intro d hd m hm
    rw [net_lag_floor h ho hi (by omega : 0 < d),sub_nonneg]
    exact Int.floor_mono (by linarith only [ha d (by omega) m hm,he])
  intro l hl
  have ht : 4/(q:ℝ) < lagTail x b - lagError (x b)/2 - lagTail x (b+1) := by
    linarith only [lag_tail_step x b,hw,show 8/(q:ℝ) = 2*(4/(q:ℝ)) by ring]
  obtain ⟨d,hd,k,hk,hk'⟩ := lag_mesh hq' ht l
  have hdl := (mem_Ico.mp hd).1
  refine ⟨d,hd,?_⟩
  intro m hm
  have ht' : lagTail x (b+d) < lagError (x b)/2 := hD _ (by omega)
  have hk₁ : ⌊lagLevel x (b+m) d⌋ < k := by
    apply Int.floor_lt.mpr
    rw [lag_tail_level]
    linarith only [hk,lag_tail_nonneg hp hs (b+m+d),
      (lag_tail_decreases hp).antitone (show b+1 ≤ b+m by omega)]
  have hk₂ : k ≤ ⌊lagLevel x b d⌋ := by
    apply Int.le_floor.mpr
    rw [lag_tail_level]
    linarith only [hk',ht']
  rw [net_lag_floor h ho hi (by omega : 0 < d)]
  omega

end FormalDerivativeCollatz.Coupling
