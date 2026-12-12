import FormalDerivativeSzpiro.FieldCastLocal

/-! The integer budget pays the optimal local charges even at ramified primes. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

/-- The local residues of r,s,t need not be 0 or 1 after base change. -/
theorem cast_charges {a b c R r s t x y : ℤ} (hp : primitiveOrders a b c)
    (hR : 0 ≤ R) (hC : c ≠ 0 → 0 < R) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a = r+2*s+3*x) (hb : b = t+2*y) :
    let m := min (3*(a-b)) (2*(a-b))
    let u := bestShift m
    let f := orderCharge (c+u) u
    6*f-u ≤ 6*R+4*r+2*s+3*t ∧ f ≤ R+2*r+2*s+2*t := by
  let m := min (3*(a-b)) (2*(a-b))
  have hm : m = 2*a-3*b := by
    obtain ⟨ha₀,hb₀,_,h,_,_⟩ := hp
    unfold m
    rcases h with h|h
    · rw [min_eq_left (by omega)]
      omega
    · rw [min_eq_right (by omega)]
      omega
  have he : m + (4*r+2*s+3*t) = 6*(r+s+x-y) := by
    rw [hm,ha,hb]
    ring
  have he' : m%6 + (4*r+2*s+3*t) = 6*(r+s+x-y-m/6) := by
    rw [Int.emod_def]
    linarith
  change 6 * orderCharge (c+bestShift m) (bestShift m) - bestShift m ≤ _ ∧
    orderCharge (c+bestShift m) (bestShift m) ≤ _
  have hc : 0 ≤ c := hp.2.2.1
  by_cases h : m % 6 = 0
  · simp only [bestShift,ite_eq_left h,add_zero,orderCharge,ite_true]
    split <;> omega
  · have hpos : 0 < 4*r+2*s+3*t := by omega
    have hmin : 6 ≤ m%6+(4*r+2*s+3*t) := by omega
    have hu : bestShift m ≠ 0 := by unfold bestShift; omega
    have hd : c + bestShift m ≠ 0 := by unfold bestShift; omega
    rw [orderCharge,ite_eq_right hd,ite_eq_right hu,bestShift,ite_eq_right h]
    omega

private theorem ordNatMul (P : Place K) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ord P ((a*b:ℕ):K) = ord P (a:K) + ord P (b:K) := by
  rw [Nat.cast_mul,ord_mul P (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]

private theorem ordNatPow (P : Place K) {a : ℕ} (ha : 0 < a) (k : ℕ) :
    ord P ((a^k:ℕ):K) = k * ord P (a:K) := by
  rw [Nat.cast_pow,ord_pow P (by exact_mod_cast ha.ne')]

theorem cast_budget (P : Place K) {T : PrimitiveDifference} (D : T.Parts) :
    let u := bestShift (raw P (castRatio K T))
    let f := orderCharge (pole P (castRatio K T)+u) u
    6*f-u ≤ ord P (D.budget:K) ∧ f ≤ ord P (D.conductor:K) := by
  obtain ⟨hp,hpole,hraw⟩ := cast_data P T
  obtain ⟨hr,hs,ht,hx,hy⟩ := D.positive
  have hR := absRad_pos T.C
  have ha : ord P (T.A.natAbs:K) =
      ord P (D.r:K) + 2 * ord P (D.s:K) + 3 * ord P (D.x:K) := by
    rw [D.left]
    repeat' rw [ordNatMul P (by positivity) (by positivity)]
    repeat' rw [ordNatPow P (by positivity)]
    norm_num
  have hb : ord P (T.B.natAbs:K) = ord P (D.t:K) + 2 * ord P (D.y:K) := by
    rw [D.right]
    repeat' rw [ordNatMul P (by positivity) (by positivity)]
    repeat' rw [ordNatPow P (by positivity)]
    norm_num
  have h := cast_charges hp (cast_nonneg P hR.ne') (cast_radical P T.hc)
    (cast_nonneg P hr.ne') (cast_nonneg P hs.ne') (cast_nonneg P ht.ne') ha hb
  dsimp only
  rw [hpole,hraw,PrimitiveDifference.Parts.budget,PrimitiveDifference.Parts.conductor]
  repeat' rw [ordNatMul P (by positivity) (by positivity)]
  repeat' rw [ordNatPow P (by positivity)]
  norm_num only [Nat.cast_ofNat]
  exact h

theorem cast_term_le (P : Place K) {T : PrimitiveDifference} (D : T.Parts)
    {L : ℝ} (hL : 6 ≤ L) :
    castTerm T.C.natAbs P - castTerm D.budget P - (L-6)*castTerm D.conductor P ≤
      target L (castRatio K T) P := by
  let u := bestShift (raw P (castRatio K T))
  let f := orderCharge (pole P (castRatio K T)+u) u
  obtain ⟨hq,hf⟩ := cast_budget P D
  have hq' : 6*(f:ℝ) - u ≤ (ord P (D.budget:K) : ℝ) := by exact_mod_cast hq
  have hf' : (f:ℝ) ≤ (ord P (D.conductor:K) : ℝ) := by exact_mod_cast hf
  have he := (cast_data P T).2.1
  unfold castTerm
  rw [← mul_assoc,← sub_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg P)
  change _ ≤ ((pole P (castRatio K T) + u : ℤ) : ℝ) - L * (f:ℝ)
  rw [Int.cast_add,he]
  linarith [mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr hL)]

end FormalDerivative.Szpiro.FieldProfile
