import FormalDerivativeParity.Problems.F2RationalReading

/-!
# 特征二有限域上的固定和乘法导子

固定目标，先在同一个一次因子下平移平方，令搭档的次首项遍历底域。
再对搭档使用乘积方程，消去所有一次式的额外读数。
-/

namespace FormalDerivativeParity.CharTwoRational

open Polynomial F2Leading
open F2Rational (Rigid powers stable_zero)

noncomputable section

variable {k : Type*} [Field k] [Finite k] [CharP k 2]
variable {H : k[X]} {D : k[X] → RatFunc k} {j m : ℕ}
local notation "K" => RatFunc k
local notation "ι" => algebraMap k[X] K

omit [Finite k] [CharP k 2] in
private theorem row (hw : D ∈ F2Rational.residual H m)
    {A : k[X]} (ma : A.Monic) (da : A.natDegree = m) (hm : 1 ≤ m)
    {a : k} (mp : (H - (X + C a) * A).Monic) (dp : (H - (X + C a) * A).natDegree = m) :
    ι (X + C a) * D A + ι A * D (X + C a) = D H - D (H - (X + C a) * A) := by
  have e := hw.2.2.2 _ mp dp (Or.inr (by
    rw [sub_sub_cancel]
    exact product_not_irred (monic_X_add_C _) ma (by simp) (by omega)))
  rw [sub_sub_cancel, hw.2.2.1 _ _ (monic_X_add_C _) ma
    (Or.inr (Or.inr ⟨_, mp, dp, (sub_sub_cancel _ _).symm⟩))] at e
  exact e

/-- Every square displacement is invisible on the product X^j (X+u)^2. -/
private theorem square_zero (hw : D ∈ F2Rational.residual H (j + 2)) (t : k) :
    D (X ^ (j + 2) + C t * X ^ j) = 0 := by
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective (frobenius_inj k 2) t
  rw [frobenius_def] at hu
  have eq : X ^ (j + 2) + C t * X ^ j = X ^ j * (X + C u) ^ 2 := by
    rw [← hu, map_pow, CharTwo.add_sq, pow_add]; ring
  have ml := monic_X_add_C u
  have ms := ml.pow 2
  have ds : ((X + C u) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have z : D ((X + C u) ^ 2) = 0 := by
    rw [sq] at ds ms ⊢
    rw [hw.2.2.1 _ _ ml ml (Or.inl ⟨ms, by omega⟩), CharTwo.add_self_eq_zero]
  rw [eq, hw.2.2.1 _ _ (monic_X_pow _) ms (Or.inl
    ⟨(monic_X_pow _).mul ms, by rw [(monic_X_pow _).natDegree_mul ms, natDegree_X_pow, ds]⟩),
    z, powers hw _ (by omega), mul_zero, mul_zero, add_zero]

/-- Fix b. For any desired next factor X+a, find a partner P of degree j+2.
The difference of readings is a multiple of X^j, one degree below the boundary. -/
theorem square_partner (hH : H.Monic) (dH : H.natDegree = j + 2 + 1)
    (hw : D ∈ F2Rational.residual H (j + 2)) (a : k) :
    let b := H.coeff (j + 2) - 1
    let U := H - (X + C b) * X ^ (j + 2)
    ∃ (P : k[X]) (t : k), P.Monic ∧ P.natDegree = j + 2 ∧
      (H - (X + C a) * P).Monic ∧ (H - (X + C a) * P).natDegree = j + 2 ∧
      D U - D P = ι (C t * X ^ j) * D (X + C b) := by
  intro b U
  let t := a - (H.coeff (j + 2) - U.coeff (j + 1) - 1)
  let A : k[X] := X ^ (j + 2) + C t * X ^ j
  have low : (C t * X ^ j).natDegree ≤ j := by
    apply natDegree_mul_le.trans
    simp
  have ma : A.Monic := (monic_X_pow _).add_of_left (by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (show (C t * X ^ j).natDegree < j + 2 from by omega)))
  have da : A.natDegree = j + 2 := by
    unfold A
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  have at_b (B : k[X]) (mb : B.Monic) (db : B.natDegree = j + 2)
      (cb : B.coeff (j + 1) = 0) :
      (H - (X + C b) * B).Monic ∧ (H - (X + C b) * B).natDegree = j + 2 := by
    have e := alignAt hH dH mb db
    dsimp only at e
    rw [coeff_X_mul, cb, sub_zero] at e
    exact e
  have u := at_b _ (monic_X_pow _) (natDegree_X_pow _) (by simp [coeff_X_pow])
  have p := at_b A ma da (by
    unfold A
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := C t * X ^ j) (by omega)]
    simp [coeff_X_pow])
  let P := H - (X + C b) * A
  have cp : P.coeff (j + 1) = U.coeff (j + 1) - t := by
    have e : P = U - (C t * X ^ (j + 1) + C (b * t) * X ^ j) := by
      unfold P U A
      rw [map_mul, pow_succ X j]; ring
    rw [e, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul]
    simp [coeff_X_pow]
  have pp := alignAt hH dH p.1 p.2
  dsimp only at pp
  have ea : H.coeff (j + 2) - (X * P).coeff (j + 2) - 1 = a := by
    rw [coeff_X_mul, cp]; unfold t; ring
  change (H - (X + C (H.coeff (j + 2) - (X * P).coeff (j + 2) - 1)) * P).Monic ∧
    (H - (X + C (H.coeff (j + 2) - (X * P).coeff (j + 2) - 1)) * P).natDegree = j + 2 at pp
  rw [ea] at pp
  refine ⟨P, t, p.1, p.2, pp.1, pp.2, ?_⟩
  have ru := row hw (monic_X_pow _) (natDegree_X_pow _) (by omega) u.1 u.2
  have rp := row hw ma da (by omega) p.1 p.2
  rw [powers hw _ le_rfl, mul_zero, zero_add] at ru
  rw [show D A = 0 from square_zero hw t, mul_zero, zero_add] at rp
  change ι A * D (X + C b) = D H - D P at rp
  change ι (X ^ (j + 2)) * D (X + C b) = D H - D U at ru
  unfold A at rp
  rw [map_add, add_mul] at rp
  linear_combination ru - rp

omit [Finite k] [CharP k 2] in
private theorem cmul (V : Submodule k K) {z : K} (hz : z ∈ V) (a : k) : ι (C a) * z ∈ V := by
  have eq : ι (C a) = algebraMap k K a := by
    rw [IsScalarTower.algebraMap_apply k k[X] K, Polynomial.algebraMap_eq]
  rw [eq, ← Algebra.smul_def]
  exact V.smul_mem a hz

omit [Finite k] [CharP k 2] in
private theorem below {A : k[X]} (da : A.natDegree ≤ m) (hm : 1 ≤ m) :
    (A - C (A.coeff m) * X ^ m).natDegree < m := by
  apply Nat.lt_of_le_pred (by omega)
  rw [Nat.pred_eq_sub_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub, coeff_C_mul, coeff_X_pow]
  by_cases e : i = m
  · simp [e]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]
    simp [e]

/-- The unaccounted top multiple of every linear reading is already in V.
Subtracting the case a=0 cancels the same reference partner U and the same H. -/
private theorem top_linear (hH : H.Monic) (dH : H.natDegree = j + 2 + 1)
    (hw : D ∈ F2Rational.residual H (j + 2)) (V : Submodule k K)
    (top : ∀ P : k[X], P.Monic → P.natDegree = j + 2 → D P ∈ V)
    (short : ∀ B : k[X], B.natDegree < j + 2 → ∀ a : k, ι B * D (X + C a) ∈ V)
    (a : k) : ι (X ^ (j + 2)) * D (X + C a) ∈ V := by
  let b := H.coeff (j + 2) - 1
  let U := H - (X + C b) * X ^ (j + 2)
  have compare (c : k) :
      ι X * D U + ι (X ^ (j + 2)) * D (X + C c) - D H ∈ V := by
    obtain ⟨P, t, mp, dp, mq, dq, delta⟩ := square_partner hH dH hw c
    have r := row hw mp dp (by omega) mq dq
    have ds : (X * (C t * X ^ j)).natDegree < j + 2 := by
      have z := natDegree_mul_le (p := (C t : k[X])) (q := X ^ j)
      have v := natDegree_mul_le (p := (X : k[X])) (q := C t * X ^ j)
      rw [natDegree_C, natDegree_X_pow] at z
      rw [natDegree_X] at v
      omega
    have first := short _ ds b
    rw [map_mul, mul_assoc, ← delta] at first
    have less := below dp.le (by omega)
    rw [show P.coeff (j + 2) = 1 from dp ▸ mp.coeff_natDegree, C_1, one_mul] at less
    have second := short _ less c
    rw [map_sub] at second
    have third := cmul V (top P mp dp) c
    have last := top _ mq dq
    rw [map_add, add_mul] at r
    convert V.sub_mem (V.sub_mem (V.sub_mem first second) third) last using 1
    change ι X * D U + _ - D H = ι X * (D U - D P) - _ - _ - _
    linear_combination r
  have z := compare 0
  rw [C_0, add_zero, hw.1, mul_zero, add_zero] at z
  convert V.sub_mem (compare a) z using 1
  ring

/-- Add only products of degree < m with a linear reading. The previous lemma
supplies the missing degree m, so the combined finite span is X-stable. -/
private theorem top_zero (hH : H.Monic) (dH : H.natDegree = j + 2 + 1)
    (hw : D ∈ F2Rational.residual H (j + 2)) :
    D H = 0 ∧ ∀ A : k[X], A.Monic → A.natDegree = j + 2 → D A = 0 := by
  let _ := Fintype.ofFinite k
  let I := {A : k[X] // A.Monic ∧ A.natDegree = j + 2}
  let J := ↥(degreeLT k (j + 2))
  have : Finite J := Finite.of_injective (degreeLTEquiv k (j + 2)) (degreeLTEquiv k _).injective
  let f : I ⊕ (J × k) → K := Sum.elim (fun A => D A.val)
    (fun z => ι z.1.val * D (X + C z.2))
  let V := Submodule.span k (Set.range f)
  have top (A : k[X]) (ma : A.Monic) (da : A.natDegree = j + 2) : D A ∈ V :=
    Submodule.subset_span ⟨.inl ⟨A, ma, da⟩, rfl⟩
  have short (B : k[X]) (db : B.natDegree < j + 2) (a : k) : ι B * D (X + C a) ∈ V := by
    have mem : B ∈ degreeLT k (j + 2) :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr db))
    exact Submodule.subset_span ⟨.inr (⟨B, mem⟩, a), rfl⟩
  have full (B : k[X]) (db : B.natDegree ≤ j + 2) (a : k) : ι B * D (X + C a) ∈ V := by
    have lo := short _ (below db (by omega)) a
    have hi := cmul V (top_linear hH dH hw V top short a) (B.coeff (j + 2))
    rw [map_sub, map_mul, sub_mul, mul_assoc] at lo
    exact (V.sub_mem_iff_left hi).mp lo
  obtain ⟨b, mb, db⟩ := align hH dH (monic_X_pow _) (natDegree_X_pow _)
  have r := row hw (monic_X_pow _) (natDegree_X_pow _) (by omega) mb db
  rw [powers hw _ le_rfl, mul_zero, zero_add] at r
  have dh : D H ∈ V := by
    apply (V.sub_mem_iff_left (top _ mb db)).mp
    rw [← r]
    exact full _ (natDegree_X_pow _).le b
  have vanish : ∀ i, f i = 0 := by
    apply stable_zero f
    rintro (⟨A, ma, da⟩ | ⟨B, a⟩)
    · change ι X * D A ∈ V
      obtain ⟨c, mp, dp⟩ := align hH dH ma da
      have e := row hw ma da (by omega) mp dp
      rw [map_add, add_mul] at e
      apply (V.add_mem_iff_left (cmul V (top A ma da) c)).mp
      apply (V.add_mem_iff_left (full A da.le c)).mp
      rw [e]
      exact V.sub_mem dh (top _ mp dp)
    · change ι X * (ι B.val * D (X + C a)) ∈ V
      rw [← mul_assoc, ← map_mul]
      apply full
      have lt : B.val.natDegree < j + 2 := by
        by_cases h : B.val = 0
        · simp [h]
        exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp B.property)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
  have z (x : K) (hx : x ∈ V) : x = 0 := by
    have bot : V ≤ ⊥ := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_bot k).mpr (vanish i))
    exact (Submodule.mem_bot k).mp (bot hx)
  exact ⟨z _ dh, fun A ma da => z _ (top A ma da)⟩

/-- No local condition on H is needed for this algebraic identity. -/
theorem rigid (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) : Rigid H m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro D hw
  obtain ⟨dh, top⟩ := top_zero hH dH hw
  refine ⟨dh, ?_⟩
  intro A ma da
  let i := j + 2 - A.natDegree
  have mx := (monic_X_pow i).mul ma
  have deg : (X ^ i * A).natDegree = j + 2 := by
    rw [(monic_X_pow i).natDegree_mul ma, natDegree_X_pow]; unfold i; omega
  have eq := top _ mx deg
  rw [hw.2.2.1 _ _ (monic_X_pow _) ma (Or.inl ⟨mx, deg.le⟩),
    powers hw _ (by unfold i; omega), mul_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (fun e =>
    (monic_X_pow i).ne_zero (IsFractionRing.injective k[X] K (e.trans (map_zero ι).symm)))

theorem finrank_readings (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) :
    Module.finrank K (F2Rational.readings H m) = 1 + Nat.card {Q // Good H m Q} :=
  F2Rational.finrank_of_rigid hH dH (by omega) (rigid hH dH hm)

theorem hasGoldbach_iff_extra (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m) :
    HasGoldbachAtDegree H m ↔ 1 < Module.finrank K (F2Rational.readings H m) :=
  F2Rational.hasGoldbach_of_rigid_iff hH dH (by omega) (rigid hH dH hm)

end

end FormalDerivativeParity.CharTwoRational
