import FormalDerivativeRiemann.DedekindBandRectangle

/-! Each violating scale carries a full Cartesian product of allowed endpoints. The sign is independent of the requested size and the scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_persistent {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) :
    ∃ positive : Bool, ∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ n l r : ℕ,
      N ≤ n ∧ 2 ≤ n ∧ n ≤ 6*l ∧ l + bandRadius n a < r ∧ r + bandRadius n a ≤ 2*n ∧
      ∀ u ∈ Icc l (l + bandRadius n a), ∀ v ∈ Icc r (r + bandRadius n a),
        C * (n:ℝ)^(a-1) < if positive then primeBandError K v - primeBandError K u
          else primeBandError K u - primeBandError K v := by
  obtain ⟨sgn,hs⟩ := primeBand_direction K hz hlt ha hρ
  refine ⟨sgn,fun C hC N => ?_⟩
  obtain ⟨n,hn,hn2,i,hi,hi',he⟩ := hs (C+2) N
  have hb := bandRadius_le hn2 (hρ.trans hlt).le
  have hp : 0 < (n:ℝ)^(a-1) := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < n by omega)) _
  cases sgn
  · simp only [Bool.false_eq_true,↓reduceIte] at he ⊢
    have hsep : n/2 + 2 * bandRadius n a < i := by
      by_contra! h
      have ht := primeBand_shift K hn2 (by omega : n ≤ 6*(n/2)) hi h
      linarith only [he,ht,hp,mul_nonneg hC hp.le]
    refine ⟨n,n/2,i-bandRadius n a,hn,hn2,by omega,by omega,by omega,?_⟩
    intro u hu v hv
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
    obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
    have hl := primeBand_shift K (a := a) hn2 (by omega : n ≤ 6*(n/2)) hu1 (by omega)
    have hr := primeBand_shift K (a := a) hn2 (by omega : n ≤ 6*v) (by omega : v ≤ i) (by omega)
    linarith only [he,hl,hr]
  · simp only [↓reduceIte] at he ⊢
    have hsep : n/2 < i := by
      by_contra! h
      rw [le_antisymm h hi,sub_self] at he
      exact he.not_ge (by positivity)
    refine ⟨n,n/2-bandRadius n a,i,hn,hn2,by omega,by omega,by omega,?_⟩
    intro u hu v hv
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
    obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
    have hl := primeBand_shift K (a := a) hn2 (by omega : n ≤ 6*u) (by omega : u ≤ n/2) (by omega)
    have hr := primeBand_shift K (a := a) hn2 (by omega : n ≤ 6*i) hv1 (by omega)
    linarith only [he,hl,hr]

end FormalDerivativeRiemann.Dedekind
