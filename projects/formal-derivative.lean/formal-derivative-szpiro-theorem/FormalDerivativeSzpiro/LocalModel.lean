import FormalDerivativeSzpiro.LocalMinimal
import FormalDerivativeSzpiro.MordellReduction
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! Local minimal equations from the original short equation, including poles. -/
namespace FormalDerivative.Szpiro

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve
open scoped WithZero

variable {K : Type*} [Field K]

theorem mordellModel_c₆ (u v : K) :
    (mordellModel u v).c₆ = -(12^3) * v := by
  simp [mordellModel, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem scale_mordell (u v : K) (s : Kˣ) :
    (⟨s, 0, 0, 0⟩ : VariableChange K) • mordellModel u v =
      mordellModel ((↑s⁻¹ : K)^4 * u) ((↑s⁻¹ : K)^6 * v) := by
  ext <;> simp [variableChange_def, mordellModel] <;> ring

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]

private theorem local_lift {x : K} (h : valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  apply mem_integers_of_valuation_le_one
  intro P
  have he : P = maximalIdeal R := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal P.isMaximal
  rwa [he]

private theorem scaled_order (V : Valuation K ℤᵐ⁰) {s x : K} {q a : ℤ}
    (hs : V s = WithZero.exp q) (hx : V x = WithZero.exp (-a)) (n : ℕ) :
    V (s^n * x) = WithZero.exp (-(a - n*q)) := by
  rw [map_mul, map_pow, hs, hx, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
  congr 1
  ring

private theorem difference_orders (V : Valuation K ℤᵐ⁰) {x y : K} {a b d : ℤ}
    (hx : V x = WithZero.exp (-a)) (hy : V y = WithZero.exp (-b))
    (hd : V (x-y) = WithZero.exp (-d)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ d ∧ (0 < d → (0 < a ↔ 0 < b)) := by
  have hz := V.map_sub x y
  have hl := V.map_add (x-y) y
  have hr := V.map_sub x (x-y)
  rw [sub_add_cancel] at hl
  rw [sub_sub_cancel] at hr
  simp only [hx, hy, hd, le_max_iff, WithZero.exp_le_exp] at hz hl hr
  omega

/-- A single change of variables realizes both the minimal discriminant
order and the reduction charge. The three input valuations may be negative. -/
theorem local_model_of_orders {u v : K} {a b c : ℤ}
    (h12 : valuation K (maximalIdeal R) (12 : K) = 1)
    (hu : valuation K (maximalIdeal R) u = WithZero.exp (-a))
    (hv : valuation K (maximalIdeal R) v = WithZero.exp (-b))
    (hw : valuation K (maximalIdeal R) (u^3-v^2) = WithZero.exp (-c)) :
    let m := min (3*a) (2*b)
    let q := m / 12
    let d := c - 12*q
    let f := orderCharge d (m - 12*q)
    ∃ C : VariableChange K, let E := C • mordellModel u v
      E.IsMinimal R ∧ valuation K (maximalIdeal R) E.Δ = WithZero.exp (-d) ∧
      (f = 0 ↔ E.HasGoodReduction R) ∧ (f = 1 ↔ E.HasMultiplicativeReduction R) ∧
      (f = 2 ↔ E.HasAdditiveReduction R) := by
  let V := valuation K (maximalIdeal R)
  let m := min (3*a) (2*b)
  let q := m / 12
  obtain ⟨s, hs⟩ := valuation_surjective K (maximalIdeal R) (WithZero.exp q)
  have hs0 : s ≠ 0 := (Valuation.ne_zero_iff V).mp (hs ▸ WithZero.exp_ne_zero)
  let U := s^4*u
  let T := s^6*v
  have hu' : V U = WithZero.exp (-(a-4*q)) := by
    simpa only [Nat.cast_ofNat] using scaled_order V hs hu 4
  have hv' : V T = WithZero.exp (-(b-6*q)) := by
    simpa only [Nat.cast_ofNat] using scaled_order V hs hv 6
  have hw' : V (U^3-T^2) = WithZero.exp (-(c-12*q)) := by
    rw [show U^3-T^2 = s^12*(u^3-v^2) by unfold U T; ring]
    simpa only [Nat.cast_ofNat] using scaled_order V hs hw 12
  have ha : 0 ≤ a-4*q := by unfold q m; omega
  have hb : 0 ≤ b-6*q := by unfold q m; omega
  have hmin : min (3*(a-4*q)) (2*(b-6*q)) = m-12*q := by unfold m; omega
  have hU : V (U^3) = WithZero.exp (-(3*(a-4*q))) := by
    rw [map_pow, hu', ← WithZero.exp_nsmul, nsmul_eq_mul]
    simp
    ring
  have hT : V (T^2) = WithZero.exp (-(2*(b-6*q))) := by
    rw [map_pow, hv', ← WithZero.exp_nsmul, nsmul_eq_mul]
    simp
    ring
  obtain ⟨hc, hrel⟩ := difference_orders V hU hT hw' (by omega) (by omega)
  obtain ⟨u', hu0⟩ := local_lift R (K := K) (x := U)
    (show V U ≤ 1 by rw [hu', WithZero.exp_le_one_iff]; omega)
  obtain ⟨v', hv0⟩ := local_lift R (K := K) (x := T)
    (show V T ≤ 1 by rw [hv', WithZero.exp_le_one_iff]; omega)
  have hi : (mordellModel U T).IsIntegral R := by
    refine ⟨mordellModel u' v', ?_⟩
    ext <;> simp [mordellModel, baseChange, hu0, hv0, map_ofNat]
  have hd : V (mordellModel U T).Δ = WithZero.exp (-(c-12*q)) := by
    rw [mordellModel_discriminant, map_mul, map_pow, show V 12 = 1 from h12, hw', one_pow, one_mul]
  have h4 : V (mordellModel U T).c₄ = WithZero.exp (-(a-4*q)) := by
    rw [mordellModel_c₄, map_mul, map_pow, show V 12 = 1 from h12, hu', one_pow, one_mul]
  have h6 : V (mordellModel U T).c₆ = WithZero.exp (-(b-6*q)) := by
    rw [mordellModel_c₆, map_mul, V.map_neg, map_pow, show V 12 = 1 from h12, hv', one_pow, one_mul]
  have hh := reduction_of_orders R (mordellModel U T) h4 h6 hd ha hb
    (by rw [hmin]; unfold q; omega) hc (by intro hd0; specialize hrel hd0; omega)
  rw [hmin] at hh
  refine ⟨⟨(Units.mk0 s hs0)⁻¹, 0, 0, 0⟩, ?_⟩
  simp only [scale_mordell, inv_inv, Units.val_mk0]
  exact ⟨hh.1, hd, hh.2⟩

/-- The local quantity c - min(3a,2b) is the pole order of the actual
normalized j-invariant u³/(u³-v²). Cancellation is retained in c. -/
theorem normalized_j_pole (V : Valuation K ℤᵐ⁰) {u v : K} {a b c : ℤ}
    (hu : V u = WithZero.exp (-a)) (hv : V v = WithZero.exp (-b))
    (hw : V (u^3-v^2) = WithZero.exp (-c)) :
    max 0 (WithZero.log (V (u^3 / (u^3-v^2)))) = c - min (3*a) (2*b) := by
  have h3 : V (u^3) = WithZero.exp (-(3*a)) := by
    rw [map_pow, hu, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have h2 : V (v^2) = WithZero.exp (-(2*b)) := by
    rw [map_pow, hv, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hz := V.map_sub (u^3) (v^2)
  have hr := V.map_sub (u^3) (u^3-v^2)
  rw [sub_sub_cancel] at hr
  simp only [h3, h2, hw, le_max_iff, WithZero.exp_le_exp] at hz hr
  rw [map_div₀, h3, hw, ← WithZero.exp_sub, WithZero.log_exp]
  omega

/-- If 12 is nonzero but not necessarily a unit, the local denominator
cannot be discarded. For l = ord(12) the error is bounded independently
of the curve, including at residue characteristics 2 and 3. -/
theorem minimal_discriminant_window {u v : K} {a b c l : ℤ}
    (h12 : valuation K (maximalIdeal R) (12 : K) = WithZero.exp (-l))
    (hu : valuation K (maximalIdeal R) u = WithZero.exp (-a))
    (hv : valuation K (maximalIdeal R) v = WithZero.exp (-b))
    (hw : valuation K (maximalIdeal R) (u^3-v^2) = WithZero.exp (-c))
    (C : VariableChange K) (hC : (C • mordellModel u v).IsMinimal R) :
    let m := min (3*a) (2*b)
    let d := -WithZero.log (valuation K (maximalIdeal R) (C • mordellModel u v).Δ)
    c - m - 3*l ≤ d ∧ d ≤ c - m + 3*l + 11 := by
  let V := valuation K (maximalIdeal R)
  let W := mordellModel u v
  let m := min (3*a) (2*b)
  let q := m / 12
  let k := WithZero.log (V (↑C.u⁻¹ : K))
  have hk : V (↑C.u⁻¹ : K) = WithZero.exp k :=
    (WithZero.exp_log ((Valuation.ne_zero_iff V).mpr (Units.ne_zero _))).symm
  have h4 : V W.c₄ = WithZero.exp (-(a+2*l)) := by
    rw [mordellModel_c₄, map_mul, map_pow, h12, hu, ← WithZero.exp_nsmul,
      ← WithZero.exp_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have h6 : V W.c₆ = WithZero.exp (-(b+3*l)) := by
    rw [mordellModel_c₆, map_mul, V.map_neg, map_pow, h12, hv, ← WithZero.exp_nsmul,
      ← WithZero.exp_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hΔ : V W.Δ = WithZero.exp (-(c+3*l)) := by
    rw [mordellModel_discriminant, map_mul, map_pow, h12, hw, ← WithZero.exp_nsmul,
      ← WithZero.exp_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hmin : (C • W).IsMinimal R := hC
  have ha : V (C • W).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (C • W)]
    exact valuation_le_one _ _
  have hb : V (C • W).c₆ ≤ 1 := by
    rw [← integralModel_c₆_eq R (C • W)]
    exact valuation_le_one _ _
  rw [variableChange_c₄, scaled_order V hk h4, WithZero.exp_le_one_iff] at ha
  rw [variableChange_c₆, scaled_order V hk h6, WithZero.exp_le_one_iff] at hb
  have hd : V (C • W).Δ = WithZero.exp (-(c + 3*l - 12*k)) := by
    rw [variableChange_Δ]
    simpa only [Nat.cast_ofNat] using scaled_order V hk hΔ 12
  obtain ⟨s, hs⟩ := valuation_surjective K (maximalIdeal R) (WithZero.exp q)
  have hs0 : s ≠ 0 := (Valuation.ne_zero_iff V).mp (hs ▸ WithZero.exp_ne_zero)
  let B : VariableChange K := ⟨(Units.mk0 s hs0)⁻¹, 0, 0, 0⟩
  have hs' : V (↑B.u⁻¹ : K) = WithZero.exp q := by simpa [B] using hs
  have he : V (B • W).Δ = WithZero.exp (-(c + 3*l - 12*q)) := by
    rw [variableChange_Δ]
    simpa only [Nat.cast_ofNat] using scaled_order V hs' hΔ 12
  have hi : (B • W).IsIntegral R := by
    obtain ⟨x, hx⟩ := local_lift R (K := K) (x := s^4*u) (by
      rw [scaled_order V hs hu, WithZero.exp_le_one_iff]
      unfold q m
      omega)
    obtain ⟨y, hy⟩ := local_lift R (K := K) (x := s^6*v) (by
      rw [scaled_order V hs hv, WithZero.exp_le_one_iff]
      unfold q m
      omega)
    simp only [B, W, scale_mordell, inv_inv, Units.val_mk0]
    refine ⟨mordellModel x y, ?_⟩
    ext <;> simp [mordellModel, baseChange, hx, hy, map_ofNat]
  have hle : valuation_Δ_aux R (B • W) ≤ valuation_Δ_aux R (C • W) := by
    by_contra! h
    have hbi : ((B * C⁻¹) • C • W).IsIntegral R := by rw [mul_smul, inv_smul_smul]; exact hi
    have hh := hmin.val_Δ_maximal.2 hbi
    simp only [mul_smul, inv_smul_smul, one_smul] at hh
    exact h.not_ge (hh h.le)
  change (valuation_Δ_aux R (B • W)).val ≤ (valuation_Δ_aux R (C • W)).val at hle
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, he, hd,
    WithZero.exp_le_exp] at hle
  change c - m - 3*l ≤ -WithZero.log (V (C • W).Δ) ∧
    -WithZero.log (V (C • W).Δ) ≤ c - m + 3*l + 11
  rw [hd, WithZero.log_exp]
  unfold q m at *
  omega

/-- The first positive integer in the value group is 1. -/
private lemma first_step {z : ℤᵐ⁰} (h : 1 < z) : WithZero.exp (1 : ℤ) ≤ z := by
  have hn : z ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  rw [← WithZero.exp_log hn] at h ⊢
  rw [WithZero.one_lt_exp_iff] at h
  rw [WithZero.exp_le_exp]
  omega

/-- Equivalent discrete valuations with full image agree, not just up to a factor. -/
theorem normalized_eq {V T : Valuation K ℤᵐ⁰} (hV : Function.Surjective V)
    (hT : Function.Surjective T) (h : V.IsEquiv T) (x : K) : V x = T x := by
  obtain ⟨a, ha⟩ := hV (WithZero.exp 1)
  obtain ⟨b, hb⟩ := hT (WithZero.exp 1)
  have step : (1 : ℤᵐ⁰) < WithZero.exp (1 : ℤ) := WithZero.one_lt_exp_iff.mpr (by decide)
  have h1 (x : K) : V x ≤ 1 ↔ T x ≤ 1 := h.le_one_iff_le_one
  have ht : WithZero.exp (1 : ℤ) ≤ T a :=
    first_step (lt_of_not_ge fun he => (not_le.mpr step) (ha ▸ (h1 (x := a)).mpr he))
  have hv : WithZero.exp (1 : ℤ) ≤ V b :=
    first_step (lt_of_not_ge fun he => (not_le.mpr step) (hb ▸ (h1 (x := b)).mp he))
  have hat : T a = WithZero.exp 1 := le_antisymm
    ((h a b).mp (ha.le.trans hv) |>.trans hb.le) ht
  by_cases hx : x = 0
  · simp [hx]
  let n := WithZero.log (V x)
  have hp : WithZero.exp (1 : ℤ) ^ n = V x := by
    rw [← WithZero.exp_zsmul, zsmul_eq_mul, mul_one]
    exact WithZero.exp_log ((Valuation.ne_zero_iff V).mpr hx)
  have he : V (a ^ n) = V x := by rw [map_zpow₀, ha, hp]
  have he' := h.eq_iff.mp he
  rwa [map_zpow₀, hat, hp] at he'

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K]

/-- Passing to the actual DVR of a place preserves its normalized valuation. -/
theorem place_dvr_valuation (P : IsDedekindDomain.HeightOneSpectrum A) (x : K) :
    valuation K (maximalIdeal (P.valuation K).valuationSubring) x = P.valuation K x := by
  let V := P.valuation K
  let S := V.valuationSubring
  refine normalized_eq (valuation_surjective K (maximalIdeal S)) (valuation_surjective K P)
    (Valuation.isEquiv_iff_val_le_one.mpr ?_) x
  intro y
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := local_lift S h
    exact (V.mem_valuationSubring_iff (z : K)).mp z.property
  · intro h
    exact valuation_le_one (maximalIdeal S) (⟨y, h⟩ : S)

end FormalDerivative.Szpiro
