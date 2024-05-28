import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# 导子延拓到分式域

设 `A` 是整环，`F` 是它的分式域，`D : Derivation R A A`。
通过二阶无穷小 `F[ε]/(ε²)`（`TrivSqZeroExt F F`）把 `D` 编码为环同态

`a ↦ (a, D a)`，

再用分式域的泛性质延拓到 `F`，最后取 `ε` 分量，得到 `Derivation R F F`。

这是 F4 中“把切向导子显式延拓到函数域”的一般工具。
-/

namespace FormalDerivative

open TrivSqZeroExt

section FractionDerivation

variable {R A F : Type*}
  [CommRing R] [CommRing A] [IsDomain A] [Field F]
  [Algebra R A] [Algebra A F] [Algebra R F] [IsScalarTower R A F]
  [IsFractionRing A F]

/-- 把导子编码为到二阶无穷小环的环同态。 -/
noncomputable def derivationToDual (D : Derivation R A A) :
    A →+* TrivSqZeroExt F F where
  toFun a := TrivSqZeroExt.inl (algebraMap A F a) +
    TrivSqZeroExt.inr (algebraMap A F (D a))
  map_one' := by
    simp [D.map_one_eq_zero]
  map_zero' := by
    simp
  map_mul' a b := by
    ext
    · simp [TrivSqZeroExt.fst_mul]
    · rw [TrivSqZeroExt.snd_mul, D.leibniz]
      simp [Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc]
  map_add' a b := by
    ext <;> simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

/-- 非零元素在二阶无穷小环中的像是单位。 -/
theorem derivationToDual_isUnit (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (derivationToDual (F := F) D (y : A)) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have hfst : (derivationToDual (F := F) D (y : A)).fst = algebraMap A F (y : A) := by
    simp [derivationToDual]
  rw [hfst]
  have hy0 : (y : A) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hmap0 : algebraMap A F (y : A) ≠ 0 := by
    intro h
    apply hy0
    exact IsFractionRing.injective (R := A) (K := F) (by simpa using h)
  exact isUnit_iff_ne_zero.mpr hmap0

/-- 由导子得到分式域到二阶无穷小环的环同态。 -/
noncomputable def fractionRingHom (D : Derivation R A A) :
    F →+* TrivSqZeroExt F F :=
  IsLocalization.lift (M := nonZeroDivisors A) (S := F)
    (g := derivationToDual (F := F) D) (derivationToDual_isUnit D)

/-- 延拓后的环同态的 first component 是恒等。 -/
theorem fractionRingHom_fst (D : Derivation R A A) (x : F) :
    (fractionRingHom (F := F) D x).fst = x := by
  let g : F →+* F :=
    (TrivSqZeroExt.fstHom F F F).toRingHom.comp (fractionRingHom (F := F) D)
  have hg : g = RingHom.id F := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    simp [g, fractionRingHom, IsLocalization.lift_eq, derivationToDual]
  have h := congrArg (fun h : F →+* F => h x) hg
  simpa [g] using h

/-- 导子在分式域上的延拓。 -/
noncomputable def fractionDerivation (D : Derivation R A A) : Derivation R F F where
  toFun x := (fractionRingHom (F := F) D x).snd
  map_add' x y := by
    simp [map_add]
  map_smul' r x := by
    have hsmul : fractionRingHom (F := F) D (r • x) =
        fractionRingHom (F := F) D (algebraMap R F r) *
          fractionRingHom (F := F) D x := by
      rw [← map_mul]
      congr 1
      exact Algebra.smul_def r x
    have hconst : fractionRingHom (F := F) D (algebraMap R F r) =
        TrivSqZeroExt.inl (algebraMap R F r) := by
      rw [IsScalarTower.algebraMap_apply R A F]
      simp [fractionRingHom, IsLocalization.lift_eq, derivationToDual, D.map_algebraMap]
    have h := congrArg TrivSqZeroExt.snd hsmul
    rw [hconst, TrivSqZeroExt.snd_mul, fractionRingHom_fst] at h
    simpa [Algebra.smul_def, mul_comm] using h
  map_one_eq_zero' := by
    simp
  leibniz' x y := by
    change (fractionRingHom (F := F) D (x * y)).snd =
      x • (fractionRingHom (F := F) D y).snd +
        y • (fractionRingHom (F := F) D x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, fractionRingHom_fst, fractionRingHom_fst]
    simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

/-- 延拓导子在原环上与 `D` 一致。 -/
theorem fractionDerivation_algebraMap (D : Derivation R A A) (a : A) :
    fractionDerivation (F := F) D (algebraMap A F a) = algebraMap A F (D a) := by
  simp [fractionDerivation, fractionRingHom, IsLocalization.lift_eq, derivationToDual]

end FractionDerivation

end FormalDerivative
