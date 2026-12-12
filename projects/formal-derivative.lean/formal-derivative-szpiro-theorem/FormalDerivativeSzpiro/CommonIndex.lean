import FormalDerivativeSzpiro.TangentImage

/-! The common multiplicative index of the two inputs is controlled by
the difference itself, with no assumption on their individual heights. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference

def powerIndex (m : ℕ) := m.primeFactors.gcd (fun p => m.factorization p)
def commonIndex (T : PrimitiveDifference) := (powerIndex T.A.natAbs).gcd (powerIndex T.B.natAbs)

theorem power_of_index {m k : ℕ} (hm : m ≠ 0) (hk : k ∣ powerIndex m) :
    ∃ a : ℕ, m = a^k := by
  refine ⟨∏ p ∈ m.primeFactors, p^(m.factorization p / k),?_⟩
  rw [← Finset.prod_pow]
  apply (Nat.prod_primeFactors_pow_factorization hm).trans
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, Nat.div_mul_cancel (hk.trans (Finset.gcd_dvd hp))]

private theorem gap {a b k : ℕ} (ha : 0 < a) (hab : a^k < b^k) :
    a^k + 2^(k-1) ≤ b^k := by
  have hk : k ≠ 0 := by rintro rfl; simp at hab
  have h : a < b := lt_of_not_ge fun he => hab.not_ge (Nat.pow_le_pow_left he _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hle : a^j ≤ b^j := Nat.pow_le_pow_left h.le _
  calc
    a^(j+1) + 2^(j+1-1) ≤ b^j * a + b^j := by
      rw [pow_succ, Nat.add_sub_cancel]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hle) (Nat.pow_le_pow_left (by omega) _)
    _ = b^j*(a+1) := by ring
    _ ≤ b^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ h

variable (T : PrimitiveDifference)

theorem common_powers :
    (∃ a, T.A.natAbs = a^T.commonIndex) ∧ (∃ b, T.B.natAbs = b^T.commonIndex) :=
  ⟨power_of_index (Int.natAbs_ne_zero.mpr T.ha) (Nat.gcd_dvd_left _ _),
   power_of_index (Int.natAbs_ne_zero.mpr T.hb) (Nat.gcd_dvd_right _ _)⟩

theorem commonIndex_pos (hne : T.A.natAbs ≠ T.B.natAbs) : 0 < T.commonIndex := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := T.common_powers
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at ha hb
  exact hne (ha.trans hb.symm)

theorem commonIndex_gap (hne : T.A.natAbs ≠ T.B.natAbs) :
    2^(T.commonIndex-1) ≤ T.C.natAbs := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := T.common_powers
  have hk := T.commonIndex_pos hne
  have h₁ := Int.natAbs_pos.mpr T.ha
  have h₂ := Int.natAbs_pos.mpr T.hb
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_pow hk.ne'] at ha
    omega
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_pow hk.ne'] at hb
    omega
  have he := T.rel
  rcases lt_or_gt_of_ne hne with h|h
  · have := gap ha0 (show a^T.commonIndex < b^T.commonIndex by omega)
    omega
  · have := gap hb0 (show b^T.commonIndex < a^T.commonIndex by omega)
    omega

theorem commonIndex_log {d : ℝ} (hd : 0 < d) (hne : T.A.natAbs ≠ T.B.natAbs) :
    Real.log T.commonIndex ≤ d * Real.log T.C.natAbs +
      (d * Real.log 2 - Real.log (d * Real.log 2) - 1) := by
  have hk := T.commonIndex_pos hne
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Real.log ((2:ℝ)^(T.commonIndex-1)) ≤ Real.log T.C.natAbs :=
    Real.log_le_log (by positivity) (by exact_mod_cast T.commonIndex_gap hne)
  rw [Real.log_pow, Nat.cast_sub hk, Nat.cast_one] at hx
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (d*Real.log 2)*(T.commonIndex:ℝ) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left hx hd.le]

end FormalDerivative.Szpiro.PrimitiveDifference
