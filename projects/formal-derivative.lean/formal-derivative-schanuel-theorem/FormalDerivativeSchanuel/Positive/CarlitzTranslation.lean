import FormalDerivativeSchanuel.Positive.CarlitzSchanuelBinaryG
import FormalDerivativeSchanuel.Positive.CarlitzLogAdd
import FormalDerivativeSchanuel.ConjugatePair
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Translation at infinity for the Carlitz module
The substitution u ↦ u/(1+u) sends θ = 1/u to θ+1.
It acts nontrivially on the rational function field.
-/

noncomputable section

namespace FormalDerivativeSchanuel.Positive.OmegaGen.CarlitzTranslation

open PowerSeries

variable (F : Type*) [Field F]

private def parameter : PowerSeries F := X * (1 + X)⁻¹

private theorem parameter_zero : (parameter F).constantCoeff = 0 := by
  simp [parameter]

private theorem parameter_subst : HasSubst (parameter F) :=
  HasSubst.of_constantCoeff_zero (parameter_zero F)

private theorem parameter_one : IsUnit ((parameter F).coeff 1) := by
  rw [parameter, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff, constantCoeff_inv]
  simp

private def inverseParameter : PowerSeries F :=
  substInvOfIsUnit (parameter F) (parameter_one F)

private theorem inverse_subst : HasSubst (inverseParameter F) :=
  HasSubst.substInvOfIsUnit _ _

private def powerShift : PowerSeries F ≃+* PowerSeries F where
  toFun := subst (R := F) (parameter F)
  invFun := subst (R := F) (inverseParameter F)
  left_inv f := by
    change subst (inverseParameter F) (subst (parameter F) f) = f
    rw [subst_comp_subst_apply (parameter_subst F) (inverse_subst F),
      inverseParameter, subst_substInvOfIsUnit_right _ (parameter_zero F), X_subst]
  right_inv f := by
    change subst (parameter F) (subst (inverseParameter F) f) = f
    rw [subst_comp_subst_apply (inverse_subst F) (parameter_subst F),
      inverseParameter, subst_substInvOfIsUnit_left _ (parameter_zero F), X_subst]
  map_mul' := subst_mul (parameter_subst F)
  map_add' := subst_add (parameter_subst F)

/-- Continuous substitution at the infinite place, viewed on its fraction field. -/
def shift : LaurentSeries F ≃+* LaurentSeries F :=
  IsFractionRing.ringEquivOfRingEquiv (powerShift F)

private theorem shift_coe (a : PowerSeries F) :
    shift F (HahnSeries.ofPowerSeries ℤ F a) =
      HahnSeries.ofPowerSeries ℤ F (powerShift F a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := LaurentSeries F)
    (L := LaurentSeries F) (powerShift F) a

theorem shift_u_mul : shift F (uG F) * (1 + uG F) = uG F := by
  have hu : uG F = HahnSeries.ofPowerSeries ℤ F X := PowerSeries.coe_X.symm
  rw [hu, shift_coe]
  have hX : powerShift F X = parameter F := subst_X (parameter_subst F)
  rw [hX, parameter, map_mul]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ F)
    (PowerSeries.inv_mul_cancel (1 + X : PowerSeries F) (by simp))
  rw [map_mul, map_add, map_one] at h
  rw [mul_assoc, h, mul_one]

theorem shift_theta : shift F (thetaG F) = thetaG F + 1 := by
  have hu : uG F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  rw [thetaG, map_inv₀]
  apply (mul_right_cancel₀ (show shift F (uG F) ≠ 0 by simpa using hu))
  rw [inv_mul_cancel₀ (by simpa using hu)]
  have h := shift_u_mul F
  calc
    1 = (uG F)⁻¹ * uG F := (inv_mul_cancel₀ hu).symm
    _ = (uG F)⁻¹ * (shift F (uG F) * (1 + uG F)) := by rw [h]
    _ = ((uG F)⁻¹ + 1) * shift F (uG F) := by field_simp

private theorem shift_unitBall (z : LaurentSeries F) (hz : Valued.v z ≤ 1) :
    Valued.v (shift F z) ≤ 1 := by
  obtain ⟨a, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe F z).mp hz
  exact (LaurentSeries.val_le_one_iff_eq_coe F _).mpr ⟨_, (shift_coe F a).symm⟩

theorem shift_const (a : F) :
    shift F (algebraMap F (LaurentSeries F) a) = algebraMap F (LaurentSeries F) a := by
  rw [LaurentSeries.algebraMap_apply]
  rw [← PowerSeries.coe_C, shift_coe]
  have hc : powerShift F (PowerSeries.C a) = PowerSeries.C a := PowerSeries.subst_C _
  rw [hc]

variable [Fintype F]

theorem shift_val_le (z : LaurentSeries F) : Valued.v (shift F z) ≤ Valued.v z := by
  by_cases hz : z = 0
  · simp [hz]
  have hv : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  let m := (Valued.v z).log
  have hm : Valued.v z = WithZero.exp m := (WithZero.exp_log hv).symm
  have hpow : Valued.v (thetaG F ^ m) = Valued.v z := by
    rw [map_zpow₀, v_thetaG F, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, hm]
  have hbound : Valued.v (z / thetaG F ^ m) ≤ 1 := by
    rw [Valuation.map_div, hpow, div_self hv]
  have hb := shift_unitBall F _ hbound
  rw [map_div₀, map_zpow₀, shift_theta, Valuation.map_div, map_zpow₀,
    v_one_add_thetaG, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ← hm] at hb
  exact (div_le_one₀ (pos_of_ne_zero hv)).mp hb

theorem continuous_shift : Continuous (shift F) := by
  rw [continuous_iff_continuousAt]
  intro x s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  apply Valued.mem_nhds.mpr
  refine ⟨γ, fun y hy => hγ ?_⟩
  change Valued.v.restrict (shift F y - shift F x) < _
  rw [← map_sub]
  exact ((Valued.v.restrict_le_iff).mpr (shift_val_le F (y - x))).trans_lt hy

omit [Fintype F] in
/-- Translation preserves the coefficient field as a set, not pointwise. -/
theorem shift_mem_K {z : LaurentSeries F} (hz : z ∈ KAdjoinG F) :
    shift F z ∈ KAdjoinG F := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z h =>
      obtain rfl := Set.mem_singleton_iff.mp h
      rw [shift_theta]
      exact add_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) (one_mem _)
  | algebraMap a => rw [shift_const]; exact (KAdjoinG F).algebraMap_mem a
  | add _ _ _ _ ih ij => rw [map_add]; exact add_mem ih ij
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih ij => rw [map_mul]; exact mul_mem ih ij

def shiftK : KAdjoinG F →+* KAdjoinG F :=
  ((shift F).toRingHom.comp (KAdjoinG F).val.toRingHom).codRestrict
    (KAdjoinG F).toSubring (fun a => shift_mem_K F a.property)

variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

private theorem shift_theta_pow (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    shift F ((thetaG F) ^ (Fintype.card F ^ n)) =
      thetaG F ^ (Fintype.card F ^ n) + 1 := by
  rw [map_pow, shift_theta, hcard, ← pow_mul, add_pow_char_pow, one_pow]

theorem shift_L (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    shift F (carlitzLGen F n) = carlitzLGen F n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [carlitzLGen_succ, map_mul, map_sub, shift_theta_pow F p f hcard, shift_theta, ih,
        add_sub_add_right_eq_sub]

theorem shift_D (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    shift F (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n) =
      CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [CarlitzGen.carlitzDGen_succ, map_mul, map_sub,
        shift_theta_pow F p f hcard, shift_theta, map_pow, ih, add_sub_add_right_eq_sub]

theorem shift_exp (hcard : Fintype.card F = p ^ f) (z : LaurentSeries F) :
    shift F (expCarlitzEvalG F z) = expCarlitzEvalG F (shift F z) := by
  unfold expCarlitzEvalG
  rw [Summable.map_tsum (summable_expCarlitzEvalG F z) (shift F) (continuous_shift F)]
  apply tsum_congr
  intro n
  rw [map_mul, map_inv₀, shift_D F p f hcard, map_pow]

theorem shift_lam (hcard : Fintype.card F = p ^ f) :
    shift F (lamG₁ F) = lamG₂ F := by
  have hu : shift F (uG F) = wG (F := F) := by
    rw [show uG F = (thetaG F)⁻¹ by rw [thetaG, inv_inv], map_inv₀, shift_theta]
    rfl
  unfold lamG₁ lamG₂ logCarlitzEval
  rw [Summable.map_tsum (summable_logCarlitzEval_of_le F (uG_mem_ball F)) (shift F)
    (continuous_shift F)]
  apply tsum_congr
  intro n
  rw [map_mul, map_pow, hu, map_inv₀, shift_L F p f hcard]

/-- A fixed transcendental value is independent of the specified log(1/θ).
The previous binary log theorem supplies the two moving witnesses. -/
theorem fixed_independent_lam (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f)
    (hcrit : CarlitzLogCriterionG F) {b : LaurentSeries F}
    (hb : Transcendental (KAdjoinG F) b) (hfix : shift F b = b) :
    AlgebraicIndependent (KAdjoinG F) ![b, lamG₁ F] := by
  refine ConjugatePair.independent_of_semilinear (shiftK F) (shift F).toRingHom
    rfl hb ?_ ?_ ?_
  · change Transcendental (KAdjoinG F) (shift F b)
    rwa [hfix]
  · change ¬ AlgebraicIndependent (KAdjoinG F) ![b, shift F b]
    rw [hfix]
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (h.injective rfl)
  · change AlgebraicIndependent (KAdjoinG F) ![lamG₁ F, shift F (lamG₁ F)]
    rw [shift_lam F p f hcard]
    exact carlitzBinary_algebraicIndependent_of_criterion_G F p f hf hcard hcrit

/-- A transcendental fixed coordinate can be either the input or its exponential. -/
theorem graph_fixed_lam (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f)
    (hcrit : CarlitzLogCriterionG F) {x : LaurentSeries F} (hfix : shift F x = x)
    (ht : Transcendental (KAdjoinG F) x ∨ Transcendental (KAdjoinG F) (expCarlitzEvalG F x)) :
    (2 : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({x, lamG₁ F, expCarlitzEvalG F x, expCarlitzEvalG F (lamG₁ F)} : Set (LaurentSeries F))) := by
  let S : Set (LaurentSeries F) := {x, lamG₁ F, expCarlitzEvalG F x, expCarlitzEvalG F (lamG₁ F)}
  have aux (b : LaurentSeries F) (hb : Transcendental (KAdjoinG F) b)
      (hσ : shift F b = b) (hmem : b ∈ S) :
      (2 : Cardinal) ≤ Algebra.trdeg (KAdjoinG F) ↥(IntermediateField.adjoin (KAdjoinG F) S) := by
    have hi := fixed_independent_lam F p f hf hcard hcrit hb hσ
    refine le_trdeg_adjoin_of_subset (S := {b, lamG₁ F}) ?_
      (two_le_trdeg_adjoin_pair_G F hi)
    exact Set.insert_subset hmem (Set.singleton_subset_iff.mpr (by simp [S]))
  rcases ht with ht | ht
  · exact aux x ht hfix (by simp [S])
  · exact aux _ ht (by rw [shift_exp F p f hcard, hfix]) (by simp [S])

/-- The fixed direction and log(1/θ) are independent without a point-value criterion. -/
theorem fixed_linearIndependent_lam (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f)
    {x : LaurentSeries F} (hx : x ≠ 0) (hfix : shift F x = x) :
    LinearIndependent (KAdjoinG F) ![x, lamG₁ F] := by
  rw [linearIndependent_fin2]
  refine ⟨(carlitzBinary_linearIndependent_KAdjoin_G F p f hf hcard).ne_zero 0, ?_⟩
  intro a ha
  change a • lamG₁ F = x at ha
  rw [IntermediateField.smul_def, smul_eq_mul] at ha
  have hb := congrArg (shift F) ha
  rw [map_mul, shift_lam F p f hcard, hfix] at hb
  have hrel : (a : LaurentSeries F) * lamG₁ F +
      (-shift F (a : LaurentSeries F)) * lamG₂ F = 0 := by
    rw [neg_mul, ha, hb, add_neg_cancel]
  have hzero := (carlitzBinary_linearIndependent_adjoin_G F p f hf hcard _ _
    a.property (neg_mem (shift_mem_K F a.property)) hrel).1
  exact hx (ha.symm.trans (by rw [hzero, zero_mul]))

/-- Only the unary algebraic-value case is needed in addition to the existing
rational-value log criterion. The latter alone does not supply this input. -/
def AlgebraicLogOne : Prop :=
  ∀ z : LaurentSeries F, z ≠ 0 → IsAlgebraic (KAdjoinG F) (expCarlitzEvalG F z) →
    Transcendental (KAdjoinG F) z

/-- The fixed input can be arbitrary and need not have algebraic exponential. -/
theorem fixed_pair_of_log_criteria (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f)
    (hcrit : CarlitzLogCriterionG F) (hone : AlgebraicLogOne F)
    {x : LaurentSeries F} (hx : x ≠ 0) (hfix : shift F x = x) :
    LinearIndependent (KAdjoinG F) ![x, lamG₁ F] ∧
    (2 : Cardinal) ≤ Algebra.trdeg (KAdjoinG F)
      ↥(IntermediateField.adjoin (KAdjoinG F)
        ({x, lamG₁ F, expCarlitzEvalG F x, expCarlitzEvalG F (lamG₁ F)} : Set (LaurentSeries F))) := by
  refine ⟨fixed_linearIndependent_lam F p f hf hcard hx hfix,
    graph_fixed_lam F p f hf hcard hcrit hfix ?_⟩
  exact or_iff_not_imp_right.mpr fun h => hone x hx (not_not.mp h)

/-- Mixed point example with algebraic input 1 and transcendental exp_C(1). -/
theorem exp_one_independent_lam (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f)
    (hcrit : CarlitzLogCriterionG F) (hone : AlgebraicLogOne F) :
    AlgebraicIndependent (KAdjoinG F) ![expCarlitzEvalG F 1, lamG₁ F] := by
  apply fixed_independent_lam F p f hf hcard hcrit
  · intro h
    exact (hone 1 one_ne_zero h) isAlgebraic_one
  · rw [shift_exp F p f hcard, map_one]

end FormalDerivativeSchanuel.Positive.OmegaGen.CarlitzTranslation
