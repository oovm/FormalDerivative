import FormalDerivativeParity.Problems.F2RationalReading

/-!
# 固定和上的一次因子与低次刚性

若每个一次因子都能从同一参考读数出发实现，且读数差乘 X 后
仍在短乘积空间内，就能在有限空间内消去全部低次方向。
-/

namespace FormalDerivativeParity.FixedSumTransport

open Polynomial F2Leading
open F2Rational (Rigid powers stable_zero)

noncomputable section

variable {k : Type*} [Field k]
variable {H : k[X]} {D : k[X] → RatFunc k} {m : ℕ}
local notation "K" => RatFunc k
local notation "ι" => algebraMap k[X] K

theorem row (hw : D ∈ F2Rational.residual H m)
    {A : k[X]} (ma : A.Monic) (da : A.natDegree = m) (hm : 1 ≤ m)
    {a : k} (mp : (H - (X + C a) * A).Monic) (dp : (H - (X + C a) * A).natDegree = m) :
    ι (X + C a) * D A + ι A * D (X + C a) = D H - D (H - (X + C a) * A) := by
  have e := hw.2.2.2 _ mp dp (Or.inr (by
    rw [sub_sub_cancel]
    exact product_not_irred (monic_X_add_C _) ma (by simp) (by omega)))
  rw [sub_sub_cancel, hw.2.2.1 _ _ (monic_X_add_C _) ma
    (Or.inr (Or.inr ⟨_, mp, dp, (sub_sub_cancel _ _).symm⟩))] at e
  exact e

/-- The reference U is common to all c. No success assumption occurs here. -/
def Covers (H : k[X]) (m : ℕ) (D : k[X] → K) (V : Submodule k K) : Prop :=
  ∃ U : k[X], ∀ c : k, ∃ P : k[X], P.Monic ∧ P.natDegree = m ∧
    (H - (X + C c) * P).Monic ∧ (H - (X + C c) * P).natDegree = m ∧
    ι X * (D U - D P) ∈ V

def Sufficient (H : k[X]) (m : ℕ) (D : k[X] → K) : Prop :=
  ∀ V : Submodule k K, (∀ B : k[X], B.natDegree < m → ∀ a : k, ι B * D (X + C a) ∈ V) →
    Covers H m D V

private theorem cmul (V : Submodule k K) {z : K} (hz : z ∈ V) (a : k) : ι (C a) * z ∈ V := by
  have eq : ι (C a) = algebraMap k K a := by
    rw [IsScalarTower.algebraMap_apply k k[X] K, Polynomial.algebraMap_eq]
  rw [eq, ← Algebra.smul_def]
  exact V.smul_mem a hz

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
private theorem top_linear (hm : 2 ≤ m)
    (hw : D ∈ F2Rational.residual H m) (V : Submodule k K)
    (top : ∀ P : k[X], P.Monic → P.natDegree = m → D P ∈ V)
    (short : ∀ B : k[X], B.natDegree < m → ∀ a : k, ι B * D (X + C a) ∈ V)
    (cover : Covers H m D V) (a : k) : ι (X ^ m) * D (X + C a) ∈ V := by
  obtain ⟨U, pick⟩ := cover
  have compare (c : k) :
      ι X * D U + ι (X ^ m) * D (X + C c) - D H ∈ V := by
    obtain ⟨P, mp, dp, mq, dq, first⟩ := pick c
    have r := row hw mp dp (by omega) mq dq
    have less := below dp.le (by omega)
    rw [show P.coeff m = 1 from dp ▸ mp.coeff_natDegree, C_1, one_mul] at less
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

variable [Finite k]

/-- Add only products of degree < m with a linear reading. The previous lemma
supplies the missing degree m, so the combined finite span is X-stable. -/
private theorem top_zero (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 2 ≤ m) (hw : D ∈ F2Rational.residual H m) (cover : Sufficient H m D) :
    D H = 0 ∧ ∀ A : k[X], A.Monic → A.natDegree = m → D A = 0 := by
  let _ := Fintype.ofFinite k
  let I := {A : k[X] // A.Monic ∧ A.natDegree = m}
  let J := ↥(degreeLT k m)
  have : Finite J := Finite.of_injective (degreeLTEquiv k m) (degreeLTEquiv k _).injective
  let f : I ⊕ (J × k) → K := Sum.elim (fun A => D A.val)
    (fun z => ι z.1.val * D (X + C z.2))
  let V := Submodule.span k (Set.range f)
  have top (A : k[X]) (ma : A.Monic) (da : A.natDegree = m) : D A ∈ V :=
    Submodule.subset_span ⟨.inl ⟨A, ma, da⟩, rfl⟩
  have short (B : k[X]) (db : B.natDegree < m) (a : k) : ι B * D (X + C a) ∈ V := by
    have mem : B ∈ degreeLT k m :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr db))
    exact Submodule.subset_span ⟨.inr (⟨B, mem⟩, a), rfl⟩
  have full (B : k[X]) (db : B.natDegree ≤ m) (a : k) : ι B * D (X + C a) ∈ V := by
    have lo := short _ (below db (by omega)) a
    have hi := cmul V (top_linear hm hw V top short (cover V short) a) (B.coeff m)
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
      have lt : B.val.natDegree < m := by
        by_cases h : B.val = 0
        · simpa [h] using (show 0 < m by omega)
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
theorem rigid_of_cover (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 2 ≤ m)
    (cover : ∀ {D : k[X] → K}, D ∈ F2Rational.residual H m → Sufficient H m D) : Rigid H m := by
  intro D hw
  obtain ⟨dh, top⟩ := top_zero hH dH hm hw (cover hw)
  refine ⟨dh, ?_⟩
  intro A ma da
  let i := m - A.natDegree
  have mx := (monic_X_pow i).mul ma
  have deg : (X ^ i * A).natDegree = m := by
    rw [(monic_X_pow i).natDegree_mul ma, natDegree_X_pow]; unfold i; omega
  have eq := top _ mx deg
  rw [hw.2.2.1 _ _ (monic_X_pow _) ma (Or.inl ⟨mx, deg.le⟩),
    powers hw _ (by unfold i; omega), mul_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (fun e =>
    (monic_X_pow i).ne_zero (IsFractionRing.injective k[X] K (e.trans (map_zero ι).symm)))

end

end FormalDerivativeParity.FixedSumTransport
