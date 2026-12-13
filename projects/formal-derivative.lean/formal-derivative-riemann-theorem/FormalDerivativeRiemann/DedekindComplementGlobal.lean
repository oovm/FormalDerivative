import FormalDerivativeRiemann.DedekindComplementRecovery

/-! The complementary multiplicity has the same dyadic contraction and the same exponent as the original count. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem complementResidual_dyadic_upper {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (complementBand K) a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n →
      complementResidual K n - complementResidual K (n/2) ≤ D * (n:ℝ)^a := by
  obtain ⟨D,hD,N,hN⟩ := complementBand_terminal_bound K ha' h
  have hl : 0 < (Module.finrank ℚ K:ℝ) * bandLoss ℚ + bandLoss K :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (bandLoss_pos ℚ).le) (bandLoss_pos K)
  refine ⟨D + ((Module.finrank ℚ K:ℝ) * bandLoss ℚ + bandLoss K),by positivity,N,?_⟩
  intro n hn hn₂
  have he := complementBand_recover_upper K (by omega : 0 < n/2) (by omega : n/2 ≤ n)
    (by omega) (hN n hn hn₂)
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have heq : (n:ℝ) * (D * (n:ℝ)^(a-1)) = D * (n:ℝ)^a := by
    rw [Real.rpow_sub_one (zero_lt_one.trans_le hp).ne']
    field_simp
  rw [heq] at he
  rw [add_mul]
  exact he.trans (add_le_add le_rfl (le_mul_of_one_le_right hl.le (Real.one_le_rpow hp ha)))

theorem complementResidual_global_upper {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (complementBand K) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → complementResidual K n ≤ C * (n:ℝ)^a :=
  band_dyadic_global_upper ha _ (complementResidual_dyadic_upper K ha.le ha' h)

end FormalDerivativeRiemann.Dedekind
