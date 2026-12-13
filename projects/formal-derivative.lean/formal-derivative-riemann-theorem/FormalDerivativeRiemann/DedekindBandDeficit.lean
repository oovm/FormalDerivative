import FormalDerivativeRiemann.DedekindBandComplement

/-! A single large ordinary-prime deficit persists after moving both endpoints inward. The radius and the scale are unchanged. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

def bandSurplus (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ n l r : ℕ,
    N ≤ n ∧ 2 ≤ n ∧ n ≤ 6*l ∧ l + bandRadius n a < r ∧ r + bandRadius n a ≤ 2*n ∧
    ∀ u ∈ Icc l (l + bandRadius n a), ∀ v ∈ Icc r (r + bandRadius n a),
      C * (n:ℝ)^(a-1) < f v - f u

theorem ordinary_deficit_rectangle {a C : ℝ} {n i j : ℕ} (hC : 0 ≤ C) (hn : 2 ≤ n)
    (hi : n ≤ 6*i) (hij : i ≤ j)
    (h : (C+2) * (n:ℝ)^(a-1) < primeBandError ℚ i - primeBandError ℚ j) :
    i + bandRadius n a < j - bandRadius n a ∧
    ∀ u ∈ Icc i (i + bandRadius n a), ∀ v ∈ Icc (j-bandRadius n a) j,
      C * (n:ℝ)^(a-1) < primeBandError ℚ u - primeBandError ℚ v := by
  have ht : 0 < (n:ℝ)^(a-1) := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < n by omega)) _
  have hs : i + 2*bandRadius n a < j := by
    by_contra! he
    linarith only [h,primeBand_shift ℚ hn hi hij he,ht,mul_nonneg hC ht.le]
  refine ⟨by omega,?_⟩
  intro u hu v hv
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hl := primeBand_shift ℚ (a := a) hn hi hu₁ (by omega)
  have hr := primeBand_shift ℚ (a := a) hn (by omega : n ≤ 6*v) hv₂ (by omega)
  linarith only [hl,hr,h]

theorem ordinary_deficit_bound {a : ℝ} (h : ¬ bandSurplus (-primeBandError ℚ) a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n → ∀ i j : ℕ,
      n ≤ 6*i → i ≤ j → j ≤ 2*n →
      primeBandError ℚ i - primeBandError ℚ j ≤ D * (n:ℝ)^(a-1) := by
  by_contra! hf
  apply h
  intro C hC N
  obtain ⟨n,hN,hn,i,j,hi,hij,hj,he⟩ := hf (C+2) (by linarith) N
  obtain ⟨hs,hm⟩ := ordinary_deficit_rectangle hC hn hi hij he
  have hr : j - bandRadius n a + bandRadius n a = j := by omega
  refine ⟨n,i,j-bandRadius n a,hN,hn,hi,hs,by omega,?_⟩
  rw [hr]
  intro u hu v hv
  simp only [Pi.neg_apply]
  linarith only [hm u hu v hv]

end FormalDerivativeRiemann.Dedekind
