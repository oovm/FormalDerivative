import FormalDerivativeSzpiro.FieldNorm

/-! Normalize a Mordell difference place by place, removing only common
sixth powers. This uses no global generator of the scaling ideal. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

noncomputable def sixthOrder (P : Place K) (u v : K) : ℤ :=
  ord P (u^3-v^2) - 6 * (common P u v / 6)

noncomputable def sixthTerm (L : ℝ) (u v : K) (P : Place K) : ℝ :=
  let d := sixthOrder P u v
  ((d : ℝ) - L * (if d = 0 then 0 else 1)) * weight P

theorem sixth_data (P : Place K) {u v z : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : u^3-v^2 ≠ 0) (hz : u^3/(u^3-v^2) = z) :
    sixthOrder P u v = pole P z + raw P z % 6 ∧
    common P u v % 6 = raw P z % 6 := by
  have hn := normalized_j_pole (P.valuation K) (ord_spec P hu) (ord_spec P hv) (ord_spec P hw)
  rw [hz] at hn
  have he : pole P z = ord P (u^3-v^2) - common P u v := by
    simpa only [pole, ord, neg_neg, common] using hn
  have ht : base z = u^3/v^2 := by
    rw [base, ← hz]
    field_simp
    ring
  have ho : ord P (base z) = 3*ord P u - 2*ord P v := by
    have hx : base z ≠ 0 := ht.symm ▸ div_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
    have h := congrArg (ord P) ((div_eq_iff (pow_ne_zero 2 hv)).mp ht.symm)
    rw [ord_mul P hx (pow_ne_zero 2 hv),ord_pow P hu,ord_pow P hv] at h
    norm_num only [Nat.cast_ofNat] at h
    omega
  have hm : common P u v % 6 = raw P z % 6 := by
    unfold raw common
    rw [ho]
    omega
  refine ⟨?_,hm⟩
  rw [sixthOrder, he, ← hm, Int.emod_def]
  ring

theorem sixth_nonneg (P : Place K) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : u^3-v^2 ≠ 0) : 0 ≤ sixthOrder P u v := by
  rw [(sixth_data P hu hv hw rfl).1]
  exact add_nonneg (le_max_left _ _) (Int.emod_nonneg _ (by decide))

/-- In particular the correction vanishes at the critical slope. -/
theorem target_eq_sixth (P : Place K) {u v z : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : u^3-v^2 ≠ 0) (hz : u^3/(u^3-v^2) = z) (L : ℝ) :
    target L z P = sixthTerm L u v P -
      (if common P u v % 6 = 0 then 0 else (L-6)*weight P) := by
  obtain ⟨hd,hm⟩ := sixth_data P hu hv hw hz
  have hn : 0 ≤ pole P z := le_max_left _ _
  unfold target sixthTerm
  dsimp only
  rw [hd,hm]
  by_cases h : raw P z % 6 = 0
  · simp [bestShift, orderCharge, h]
  · unfold bestShift orderCharge
    split_ifs <;> first | omega | push_cast; ring

theorem sixth_compare (P : Place K) {u v z : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : u^3-v^2 ≠ 0) (hz : u^3/(u^3-v^2) = z) {L : ℝ} (hL : 6 ≤ L) :
    sixthTerm (2*L-6) u v P ≤ target L z P ∧ target L z P ≤ sixthTerm L u v P := by
  have he := sixth_data P hu hv hw hz
  have hn : 0 ≤ pole P z := le_max_left _ _
  have hpos := mul_nonneg (sub_nonneg.mpr hL) (weight_nonneg P)
  rw [target_eq_sixth P hu hv hw hz]
  unfold sixthTerm
  dsimp only
  split_ifs <;> first | omega | constructor <;> linarith

end FormalDerivative.Szpiro.FieldProfile
