import FormalDerivativeSzpiro.PlaceModels
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! A minimum over integral equations, compared with mathlib's actual
minimal equations. The local conductor here is only the tame weight. -/
namespace FormalDerivative.Szpiro

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsDiscreteValuationRing
open scoped WithZero Classical

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K] (P : HeightOneSpectrum A) (W : WeierstrassCurve K)

def DivAt (x : K) (n : ℕ) : Prop := P.valuation K x ≤ WithZero.exp (-(n : ℤ))

def IntegralAt : Prop :=
  DivAt P W.a₁ 0 ∧ DivAt P W.a₂ 0 ∧ DivAt P W.a₃ 0 ∧ DivAt P W.a₄ 0 ∧ DivAt P W.a₆ 0

def IsModelAt (E : WeierstrassCurve K) : Prop :=
  (∃ C : VariableChange K, E = C • W) ∧ IntegralAt P E

noncomputable def minDiscOrd : ℕ :=
  sInf {n : ℕ | ∃ E, IsModelAt P W E ∧ ¬ DivAt P E.Δ (n + 1)}

noncomputable def condExp : ℕ :=
  if minDiscOrd P W = 0 then 0
  else if ∃ E, IsModelAt P W E ∧ ¬ DivAt P E.Δ (minDiscOrd P W + 1) ∧ ¬ DivAt P E.c₄ 1
  then 1 else 2

theorem integralAt_iff :
    IntegralAt P W ↔ W.IsIntegral (P.valuation K).valuationSubring := by
  let S := (P.valuation K).valuationSubring
  have iff_lift (x : K) : DivAt P x 0 ↔ ∃ y : S, algebraMap S K y = x := by
    simp only [DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  simp only [IntegralAt, iff_lift]
  constructor
  · rintro ⟨h1,h2,h3,h4,h6⟩
    exact isIntegral_of_exists_lift S h1 h2 h3 h4 h6
  · intro h
    exact ⟨⟨_,integralModel_a₁_eq S W⟩, ⟨_,integralModel_a₂_eq S W⟩,
      ⟨_,integralModel_a₃_eq S W⟩, ⟨_,integralModel_a₄_eq S W⟩, ⟨_,integralModel_a₆_eq S W⟩⟩

private theorem bounded_order {v : ℤᵐ⁰} (hv : v ≤ 1) (hne : v ≠ 0) :
    ∃ n : ℕ, v = WithZero.exp (-(n : ℤ)) := by
  have h := WithZero.exp_log hne
  have hle := WithZero.exp_le_one_iff.mp (h.le.trans hv)
  refine ⟨(-WithZero.log v).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, h]

private theorem order_exists [W.IsElliptic] {E : WeierstrassCurve K} (he : IsModelAt P W E) :
    ∃ n : ℕ, P.valuation K E.Δ = WithZero.exp (-(n : ℤ)) := by
  obtain ⟨⟨C,rfl⟩,hi⟩ := he
  have hi' := (integralAt_iff P _).mp hi
  apply bounded_order
  · rw [← integralModel_Δ_eq (P.valuation K).valuationSubring (C • W)]
    exact ((integralModel (P.valuation K).valuationSubring (C • W)).Δ).property
  · exact (Valuation.ne_zero_iff _).mpr (C • W).isUnit_Δ.ne_zero

theorem minDiscOrd_attained [W.IsElliptic] :
    ∃ E, IsModelAt P W E ∧ ¬ DivAt P E.Δ (minDiscOrd P W + 1) := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ E, IsModelAt P W E ∧ ¬ DivAt P E.Δ (n+1)})
  obtain ⟨C,hC⟩ := exists_isIntegral (P.valuation K).valuationSubring W
  have hm : IsModelAt P W (C • W) := ⟨⟨C,rfl⟩, (integralAt_iff P _).mpr hC⟩
  obtain ⟨n,hn⟩ := order_exists P W hm
  refine ⟨n,_,hm,?_⟩
  rw [DivAt, hn, WithZero.exp_le_exp]
  omega

private theorem lower_bound [W.IsElliptic] {E : WeierstrassCurve K}
    (he : IsModelAt P W E) :
    P.valuation K E.Δ ≤ WithZero.exp (-(minDiscOrd P W : ℤ)) := by
  obtain ⟨n,hn⟩ := order_exists P W he
  have hle : minDiscOrd P W ≤ n := by
    apply Nat.sInf_le
    refine ⟨E,he,?_⟩
    rw [DivAt, hn, WithZero.exp_le_exp]
    omega
  rw [hn, WithZero.exp_le_exp]
  omega

theorem minimal_of_attained [W.IsElliptic] {E : WeierstrassCurve K}
    (he : IsModelAt P W E) (hd : ¬ DivAt P E.Δ (minDiscOrd P W + 1)) :
    E.IsMinimal (P.valuation K).valuationSubring ∧
      P.valuation K E.Δ = WithZero.exp (-(minDiscOrd P W : ℤ)) := by
  have hd' : P.valuation K E.Δ = WithZero.exp (-(minDiscOrd P W : ℤ)) := by
    obtain ⟨n,hn⟩ := order_exists P W he
    have hle := lower_bound P W he
    rw [DivAt, hn, WithZero.exp_le_exp] at hd
    rw [hn, WithZero.exp_le_exp] at hle
    rwa [show n = minDiscOrd P W by omega] at hn
  refine ⟨?_,hd'⟩
  have hi := (integralAt_iff P E).mp he.2
  refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
  intro B hb _
  dsimp only
  rw [one_smul]
  let S := (P.valuation K).valuationSubring
  have hB : (B • E).IsIntegral S := hb
  change (valuation_Δ_aux S (B • E)).val ≤ (valuation_Δ_aux S E).val
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    place_dvr_valuation, place_dvr_valuation, hd']
  obtain ⟨C,hC⟩ := he.1
  exact lower_bound P W ⟨⟨B*C,by rw [hC,mul_smul]⟩,(integralAt_iff P _).mpr hb⟩

/-- The same equation attains the discriminant minimum and realizes the
tame weight. No assumption on the residue characteristic is needed. -/
theorem realized_local_data [W.IsElliptic] :
    RealizedAt P W (minDiscOrd P W) (condExp P W) := by
  let S := (P.valuation K).valuationSubring
  let M := fun E : WeierstrassCurve K =>
    IsModelAt P W E ∧ ¬ DivAt P E.Δ (minDiscOrd P W + 1)
  obtain ⟨E,hE,hchoice⟩ : ∃ E, M E ∧ ((∃ X, M X ∧ ¬ DivAt P X.c₄ 1) ↔ ¬ DivAt P E.c₄ 1) := by
    by_cases h : ∃ X, M X ∧ ¬ DivAt P X.c₄ 1
    · obtain ⟨X,hX,h4⟩ := h
      exact ⟨X,hX,fun _ => h4,fun hh => ⟨X,hX,hh⟩⟩
    · obtain ⟨X,hX⟩ := minDiscOrd_attained P W
      exact ⟨X,hX,fun hh => (h hh).elim,fun hh => ⟨X,hX,hh⟩⟩
  obtain ⟨hm,hd⟩ := minimal_of_attained P W hE.1 hE.2
  have hc : P.valuation K E.c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq S E]
    exact (integralModel S E).c₄.property
  have hu : ¬ DivAt P E.c₄ 1 ↔ P.valuation K E.c₄ = 1 := by
    unfold DivAt
    constructor
    · intro h
      by_contra hn
      have hh := lt_of_le_of_ne hc hn
      apply h
      by_cases hz : P.valuation K E.c₄ = 0
      · rw [hz]; exact zero_le
      rw [← WithZero.exp_log hz] at hh ⊢
      rw [WithZero.exp_lt_one_iff] at hh
      rw [WithZero.exp_le_exp]
      omega
    · intro h
      rw [h, not_le, WithZero.exp_lt_one_iff]
      norm_num
  have hf : condExp P W = if minDiscOrd P W = 0 then 0
      else if P.valuation K E.c₄ = 1 then 1 else 2 := by
    unfold condExp
    dsimp only [M] at hchoice
    simp only [← and_assoc, hchoice, hu]
  obtain ⟨C,hC⟩ := hE.1.1
  refine ⟨C,?_⟩
  dsimp only
  rw [← hC]
  refine ⟨hm,hd,?_⟩
  rw [hasGoodReduction_iff, hasMultiplicativeReduction_iff, hasAdditiveReduction_iff,
    place_dvr_valuation, place_dvr_valuation, hd, hf]
  simp only [hm, true_and, WithZero.exp_eq_one, WithZero.exp_lt_one_iff]
  have hlt : P.valuation K E.c₄ < 1 ↔ P.valuation K E.c₄ ≠ 1 :=
    ⟨fun h => h.ne, fun h => lt_of_le_of_ne hc h⟩
  by_cases hd0 : minDiscOrd P W = 0
  · simp [hd0]
  have hp : 0 < minDiscOrd P W := Nat.pos_of_ne_zero hd0
  by_cases h4 : P.valuation K E.c₄ = 1 <;> simp [hlt,hd0,hp,h4]

theorem RealizedAt.local_data [W.IsElliptic] {d f : ℤ} (h : RealizedAt P W d f) :
    d = minDiscOrd P W ∧ f = condExp P W :=
  h.unique (realized_local_data P W)

theorem condExp_le_two : condExp P W ≤ 2 := by
  unfold condExp
  split_ifs <;> decide

theorem condExp_eq_zero_iff : condExp P W = 0 ↔ minDiscOrd P W = 0 := by
  unfold condExp
  split_ifs <;> simp_all

theorem finite_bad_places [W.IsElliptic] :
    {v : HeightOneSpectrum A | minDiscOrd v W ≠ 0}.Finite := by
  have h (x : K) := HeightOneSpectrum.Support.finite A x
  have coeff := (((h W.a₁).union (h W.a₂)).union (h W.a₃)).union (h W.a₄)
  have hs := (coeff.union (h W.a₆)).union (h W.Δ⁻¹)
  refine hs.subset ?_
  intro v hv
  contrapose hv
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_lt] at hv
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h6⟩,hinv⟩ := hv
  have hi : IntegralAt v W := by
    simpa [IntegralAt, DivAt] using And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h6)))
  have hΔ : 1 ≤ v.valuation K W.Δ := by
    rw [map_inv₀] at hinv
    have hn := (Valuation.ne_zero_iff (v.valuation K)).mpr W.isUnit_Δ.ne_zero
    simpa only [mul_inv_cancel₀ hn, mul_one] using
      mul_le_mul_of_nonneg_left hinv (show 0 ≤ v.valuation K W.Δ from zero_le)
  simp only [Set.mem_ofPred_eq, ne_eq, not_not]
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨W, ⟨⟨1,by rw [one_smul]⟩,hi⟩, ?_⟩
  exact not_le.mpr (lt_of_lt_of_le (WithZero.exp_lt_one_iff.mpr (by norm_num)) hΔ)

end FormalDerivative.Szpiro
