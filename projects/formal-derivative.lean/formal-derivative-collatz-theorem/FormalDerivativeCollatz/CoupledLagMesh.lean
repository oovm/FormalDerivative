import FormalDerivativeCollatz.CoupledLagSingle

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The mesh width depends only on the size of the target interval.
    Its location and the initial point of the block are arbitrary. -/
theorem lag_mesh {l u : ℝ} {q : ℕ} (hq : RotationDenominator q)
    (hw : 4/(q:ℝ) < u-l) (m : ℕ) :
    ∃ d ∈ Ico m (m+q), ∃ k : ℤ, l < k - d*binaryAngle ∧ k - d*binaryAngle < u := by
  obtain ⟨j,hj,k,hk⟩ := rotation_mesh_hit hq (m*binaryAngle) (-(l+u)/2)
  refine ⟨m+j,mem_Ico.mpr ⟨by omega,by omega⟩,k,?_⟩
  rw [abs_lt] at hk
  push_cast
  rw [add_mul]
  simp only [div_eq_mul_inv] at hw hk
  constructor <;> linarith

variable {x a : ℕ → ℕ}

theorem lag_single_blocks (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hs : Summable (fun j => lagError (x j)))
    {b i q : ℕ} (hb : lagTail x b < 1) (hi : b ≤ i)
    (hq : RotationDenominator q) (hw : 8/(q:ℝ) < lagError (x i)) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ d ∈ Ico m (m+q), SingleLag x b i d := by
  have he := lag_error_pos (hp i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((lag_tail_zero hs).eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+1,?_⟩
  intro m hm
  have hw' : 4/(q:ℝ) < (lagTail x i - lagError (x i)/2) - lagTail x (i+1) := by
    simp only [div_eq_mul_inv] at hw
    have ht := lag_tail_step x i
    simp only [div_eq_mul_inv]
    linarith
  obtain ⟨d,hd,k,hl,hu⟩ := lag_mesh hq hw' m
  have hm' := (mem_Ico.mp hd).1
  have hd' : lagTail x d < lagError (x i)/2 := hN d (by omega)
  exact ⟨d,hd,lag_isolate h hp hs hb hi (by omega) k hl (by linarith)⟩

theorem lag_single_syndetic (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hin : Injective x) :
    ∃ b : ℕ, ∀ i ≥ b, ∃ q : ℕ, 0 < q ∧ ∀ m : ℕ,
      ∃ d ∈ Ico m (m+q), SingleLag x b i d := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  have hs := lag_error_summable h ho hin
  obtain ⟨b,hb⟩ := ((lag_tail_zero hs).eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨b,?_⟩
  intro i hi
  have he := lag_error_pos (hp i)
  obtain ⟨B,hB⟩ := exists_nat_gt (8/lagError (x i))
  obtain ⟨q,hq,hq'⟩ := rotation_denominators_unbounded B
  have hw : 8/(q:ℝ) < lagError (x i) := by
    rw [div_lt_iff₀ (by exact_mod_cast hq'.pos : (0:ℝ) < q),mul_comm]
    exact (div_lt_iff₀ he).mp (hB.trans (by exact_mod_cast hq))
  obtain ⟨M,hM⟩ := lag_single_blocks h hp hs hb hi hq' hw
  refine ⟨M+q,by have := hq'.pos; omega,?_⟩
  intro m
  obtain ⟨d,hd,hh⟩ := hM (m+M) (by omega)
  rw [mem_Ico] at hd
  exact ⟨d,mem_Ico.mpr ⟨by omega,by omega⟩,hh⟩

end FormalDerivativeCollatz.Coupling
