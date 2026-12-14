import FormalDerivativeParity.Problems.FrobeniusRational

/-!
# 相邻次数的两个指定首项

同一个加法双射作用于目标和两端。变量伸缩保持乘法，另乘一个共同单位
保持不可约性；不把这两步合成的变换当作环同态。
-/

namespace FormalDerivativeParity.PrescribedLeading

open Polynomial F2Leading

noncomputable section

variable {k : Type*} [Field k] {r d : k}

def stretch (hr : r ≠ 0) : k[X] ≃ₐ[k] k[X] :=
  let _ := invertibleOfNonzero hr
  algEquivCMulXAddC r 0

theorem stretch_apply (hr : r ≠ 0) (A : k[X]) :
    stretch hr A = A.comp (C r * X) := by
  let _ := invertibleOfNonzero hr
  simp only [stretch, algEquivCMulXAddC_apply, C_0, add_zero]
  rfl

/-- The common unit is applied to both endpoints, even though their degrees differ. -/
def change (hr : r ≠ 0) (hd : d ≠ 0) : k[X] ≃+ k[X] where
  toFun A := C d * stretch hr A
  invFun B := (stretch hr).symm (C d⁻¹ * B)
  left_inv A := by
    dsimp only
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, C_1, one_mul, AlgEquiv.symm_apply_apply]
  right_inv B := by
    dsimp only
    rw [AlgEquiv.apply_symm_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, C_1, one_mul]
  map_add' A B := by rw [map_add, mul_add]

theorem change_apply (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    change hr hd A = C d * stretch hr A := rfl

theorem degree_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    (change hr hd A).natDegree = A.natDegree := by
  rw [change_apply, stretch_apply, natDegree_C_mul hd, natDegree_comp, natDegree_C_mul hr,
    natDegree_X, mul_one]

theorem leading_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    (change hr hd A).leadingCoeff = d * (A.leadingCoeff * r ^ A.natDegree) := by
  rw [change_apply, stretch_apply, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_C_mul hr, natDegree_X]; decide),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

theorem irreducible_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    Irreducible (change hr hd A) ↔ Irreducible A := by
  have u : IsUnit (C d) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)
  have n : ¬ Irreducible (C d) := fun h => h.not_isUnit u
  rw [change_apply, irreducible_mul_iff, MulEquiv.irreducible_iff (stretch hr)]
  simp [u, n]

/-- If there is a third field element, every target is locally admissible.
Otherwise both nonzero scalars equal one, so the change is the identity. -/
theorem admissible_change (hr : r ≠ 0) (hd : d ≠ 0) (H : k[X]) :
    GoldbachLocallyAdmissible (change hr hd H) ↔ GoldbachLocallyAdmissible H := by
  by_cases third : ∃ a : k, a ≠ 0 ∧ a ≠ 1
  · obtain ⟨a, az, ao⟩ := third
    exact iff_of_true (locallyAdmissible_of_third_element _ az ao)
      (locallyAdmissible_of_third_element _ az ao)
  push Not at third
  rw [change_apply, stretch_apply, third _ hr, third _ hd, C_1, one_mul, one_mul, comp_X]

variable {b c : k} {F : k[X]} {m : ℕ}

/-- b is the leading coefficient of F and the high endpoint; c belongs to the low endpoint. -/
def Pair (F : k[X]) (m : ℕ) (b c : k) (Q : k[X]) : Prop :=
  Q.leadingCoeff = b ∧ Q.natDegree = m + 1 ∧ Irreducible Q ∧
    (F - Q).leadingCoeff = c ∧ (F - Q).natDegree = m ∧ Irreducible (F - Q)

def count (F : k[X]) (m : ℕ) (b c : k) : ℕ := Nat.card {Q // Pair F m b c Q}

/-- Ratio c/b works precisely because the endpoint degrees differ by one. -/
def normalize (hb : b ≠ 0) (hc : c ≠ 0) (m : ℕ) : k[X] ≃+ k[X] :=
  change (div_ne_zero hc hb) (inv_ne_zero (mul_ne_zero hb (pow_ne_zero (m + 1) (div_ne_zero hc hb))))

theorem degree_normalize (hb : b ≠ 0) (hc : c ≠ 0) (m : ℕ) (A : k[X]) :
    (normalize hb hc m A).natDegree = A.natDegree :=
  degree_change _ _ _

theorem admissible_normalize (hb : b ≠ 0) (hc : c ≠ 0) (m : ℕ) (F : k[X]) :
    GoldbachLocallyAdmissible (normalize hb hc m F) ↔ GoldbachLocallyAdmissible F :=
  admissible_change _ _ _

private theorem monic_iff (hb : b ≠ 0) (hc : c ≠ 0) {A : k[X]} {i : ℕ} {u : k}
    (deg : A.natDegree = i) (h : u * (c / b) ^ i = b * (c / b) ^ (m + 1)) :
    (normalize hb hc m A).Monic ↔ A.leadingCoeff = u := by
  have hr := div_ne_zero hc hb
  have hd := mul_ne_zero hb (pow_ne_zero (m + 1) hr)
  rw [Monic, normalize, leading_change, deg, ← inv_mul_cancel₀ hd,
    mul_right_inj' (inv_ne_zero hd), ← h, mul_left_inj' (pow_ne_zero i hr)]

theorem monic_target (hb : b ≠ 0) (hc : c ≠ 0)
    (lf : F.leadingCoeff = b) (df : F.natDegree = m + 1) :
    (normalize hb hc m F).Monic :=
  (monic_iff hb hc df rfl).mpr lf

private theorem end_iff (hb : b ≠ 0) (hc : c ≠ 0) (A : k[X]) {i : ℕ} {u : k}
    (h : u * (c / b) ^ i = b * (c / b) ^ (m + 1)) :
    (normalize hb hc m A).Monic ∧ (normalize hb hc m A).natDegree = i ∧
      Irreducible (normalize hb hc m A) ↔
    A.leadingCoeff = u ∧ A.natDegree = i ∧ Irreducible A := by
  have ir : Irreducible (normalize hb hc m A) ↔ Irreducible A := irreducible_change _ _ _
  rw [degree_normalize, ir]
  by_cases da : A.natDegree = i
  · rw [monic_iff hb hc da h]
  · simp [da]

theorem pair_iff (hb : b ≠ 0) (hc : c ≠ 0) (F Q : k[X]) (m : ℕ) :
    Pair F m b c Q ↔ Good (normalize hb hc m F) m (normalize hb hc m Q) := by
  have ratio : c * (c / b) ^ m = b * (c / b) ^ (m + 1) := by
    rw [pow_succ', ← mul_assoc, mul_div_cancel₀ _ hb]
  have high := end_iff hb hc Q (m := m) (u := b) (i := m + 1) rfl
  have low := end_iff hb hc (F - Q) ratio
  unfold Pair Good
  rw [← map_sub]
  constructor
  · rintro ⟨a, b', d', rest⟩
    obtain ⟨x, y, z⟩ := high.mpr ⟨a, b', d'⟩
    exact ⟨x, y, z, low.mpr rest⟩
  · rintro ⟨a, b', d', rest⟩
    obtain ⟨x, y, z⟩ := high.mp ⟨a, b', d'⟩
    exact ⟨x, y, z, low.mp rest⟩

/-- The inverse acts on the same high endpoint and automatically restores F-Q. -/
def pairEquiv (hb : b ≠ 0) (hc : c ≠ 0) (F : k[X]) (m : ℕ) :
    {Q // Pair F m b c Q} ≃ {Q // Good (normalize hb hc m F) m Q} :=
  (normalize hb hc m).toEquiv.subtypeEquiv (fun Q => pair_iff hb hc F Q m)

theorem count_eq (hb : b ≠ 0) (hc : c ≠ 0) (F : k[X]) (m : ℕ) :
    count F m b c = Nat.card {Q // Good (normalize hb hc m F) m Q} :=
  Nat.card_congr (pairEquiv hb hc F m)

theorem finrank_eq [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hb : b ≠ 0) (hc : c ≠ 0) (lf : F.leadingCoeff = b) (df : F.natDegree = m + 1)
    (hm : p ≤ m) :
    Module.finrank (RatFunc k) (F2Rational.readings (normalize hb hc m F) m) =
      1 + count F m b c := by
  rw [count_eq hb hc]
  exact FrobeniusRational.finrank_readings p (monic_target hb hc lf df)
    ((degree_normalize hb hc m F).trans df) hm

/-- Restore the leading coefficient of each place separately. This is a permutation,
not the common map used for the two summands. -/
def place (hr : r ≠ 0) (P : k[X]) : k[X] :=
  change hr (inv_ne_zero (pow_ne_zero P.natDegree hr)) P

theorem degree_place (hr : r ≠ 0) (P : k[X]) : (place hr P).natDegree = P.natDegree :=
  degree_change _ _ _

theorem leading_place (hr : r ≠ 0) (P : k[X]) :
    (place hr P).leadingCoeff = P.leadingCoeff := by
  rw [place, leading_change, mul_comm P.leadingCoeff, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]

theorem irreducible_place (hr : r ≠ 0) (P : k[X]) :
    Irreducible (place hr P) ↔ Irreducible P := irreducible_change _ _ _

private theorem undo_place (hr : r ≠ 0) (P : k[X]) :
    place (inv_ne_zero hr) (place hr P) = P := by
  unfold place
  rw [change_apply, degree_change, change_apply, stretch_apply, stretch_apply,
    mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc (C r),
    ← map_mul, mul_inv_cancel₀ hr, C_1, one_mul, comp_X,
    inv_pow, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hr), C_1, one_mul]

def placeEquiv (hr : r ≠ 0) : k[X] ≃ k[X] where
  toFun := place hr
  invFun := place (inv_ne_zero hr)
  left_inv := undo_place hr
  right_inv P := by simpa only [inv_inv] using undo_place (inv_ne_zero hr) P

theorem place_dvd (hr : r ≠ 0) (hd : d ≠ 0) (P F : k[X]) :
    place hr P ∣ change hr hd F ↔ P ∣ F := by
  have u : IsUnit (C ((r ^ P.natDegree)⁻¹)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr)))
  have v : IsUnit (C d) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)
  rw [place, change_apply, change_apply, v.dvd_mul_left,
    mul_comm _ (stretch hr P), (associated_mul_unit_left _ _ u).dvd_iff_dvd_left,
    map_dvd_iff (stretch hr)]

/-- Positive cardinality supplies a pair with the original two coefficients. -/
theorem exists_of_count_pos (h : 0 < count F m b c) :
    ∃ P : k[X], P.leadingCoeff = c ∧ P.natDegree = m ∧ Irreducible P ∧
      (F - P).leadingCoeff = b ∧ (F - P).natDegree = m + 1 ∧ Irreducible (F - P) := by
  obtain ⟨⟨⟨Q, lq, dq, iq, lp, dp, ip⟩⟩, _⟩ := Nat.card_pos_iff.mp h
  refine ⟨F - Q, lp, dp, ip, ?_⟩
  rw [sub_sub_cancel]
  exact ⟨lq, dq, iq⟩

end

end FormalDerivativeParity.PrescribedLeading
