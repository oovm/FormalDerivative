import FormalDerivativeSchanuel.Positive.ValuationExtension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# `C∞` 中的 p 次根

特征 `p` 中，Frobenius 映射满足

`v(r-s)^p = v(r^p-s^p)`.

因此在代数闭包上选择的 p 次根映射是一致连续的。把它延拓到完备化后，由稠密性
仍满足 `R(x)^p=x`。这证明 `carlitzCInf F` 是 perfect field；并没有据此声称
整个完备化已经代数闭。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FormalDerivativeSchanuel
namespace Positive
namespace Completion

open UniformSpace
open scoped WithZeroTopology

variable {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
variable {L : Type*} [Field L] [Valued L Δ]
variable (p : ℕ) [CharP L p] [Fact p.Prime] [IsAlgClosed L]

/-- 代数闭包上的一个 p 次根选择。 -/
noncomputable def choosePRoot (hp : 0 < p) (x : L) : L :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp)

theorem choosePRoot_pow (hp : 0 < p) (x : L) : choosePRoot p hp x ^ p = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)

/-- p 次根保持差的赋值，精确到 p 次幂。 -/
theorem valuation_sub_choosePRoot (hp : 0 < p) (x y : L) :
    Valued.v (choosePRoot p hp y - choosePRoot p hp x) ^ p = Valued.v (y - x) := by
  rw [← map_pow, sub_pow_expChar, choosePRoot_pow, choosePRoot_pow]

/-- p 次根映射一致连续。 -/
theorem uniformContinuous_choosePRoot (hp : 0 < p) :
    UniformContinuous (choosePRoot (L := L) p hp) := by
  let w : Valuation L Δ := Valued.v
  have hbasis := Valued.hasBasis_uniformity L Δ
  rw [uniformContinuous_def]
  intro u hu
  obtain ⟨γ, -, hγu⟩ := hbasis.mem_iff.mp hu
  have hmem : {q : L × L | w.restrict (q.2 - q.1) < (γ ^ p).1} ∈ uniformity L :=
    hbasis.mem_of_mem trivial
  filter_upwards [hmem] with q hq
  obtain ⟨x, y⟩ := q
  apply hγu
  change Valued.v.restrict (choosePRoot p hp y - choosePRoot p hp x) < γ.1
  change w.restrict (choosePRoot p hp y - choosePRoot p hp x) < γ.1
  rw [w.restrict_lt_iff_lt_embedding]
  change w (choosePRoot p hp y - choosePRoot p hp x) < _
  have hxy' : w (y - x) <
      MonoidWithZeroHom.ValueGroup₀.embedding (f := (w : L →*₀ Δ)) (γ ^ p).1 := by
    have h := hq
    simp only [Set.mem_setOf_eq] at h
    rwa [w.restrict_lt_iff_lt_embedding] at h
  have hrootpow : w (choosePRoot p hp y - choosePRoot p hp x) ^ p = w (y - x) :=
    valuation_sub_choosePRoot p hp x y
  have hγpos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (w : L →*₀ Δ)) γ.1 := by
    exact lt_of_le_of_ne zero_le (Ne.symm (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ))
  have hγp : (γ ^ p).1 = γ.1 ^ p := rfl
  rw [hγp, map_pow] at hxy'
  rw [← hrootpow] at hxy'
  by_contra hnot
  have hnot' : ¬ w (choosePRoot p hp y - choosePRoot p hp x) <
      MonoidWithZeroHom.ValueGroup₀.embedding (f := (w : L →*₀ Δ)) γ.1 := hnot
  have hle : MonoidWithZeroHom.ValueGroup₀.embedding (f := (w : L →*₀ Δ)) γ.1 ≤
      w (choosePRoot p hp y - choosePRoot p hp x) := not_lt.mp hnot'
  have hpowle : (MonoidWithZeroHom.ValueGroup₀.embedding (f := (w : L →*₀ Δ)) γ.1) ^ p ≤
      w (choosePRoot p hp y - choosePRoot p hp x) ^ p :=
    pow_le_pow_left₀ hγpos.le hle p
  exact (not_lt.mpr hpowle) hxy'

/-- 延拓到完备化的 p 次根映射。 -/
noncomputable def completionPRoot (hp : 0 < p) : Completion L → Completion L :=
  Completion.map (choosePRoot p hp)

theorem completionPRoot_coe (hp : 0 < p) (x : L) :
    completionPRoot p hp (x : Completion L) =
      ((choosePRoot (L := L) p hp x : L) : Completion L) :=
  Completion.map_coe (uniformContinuous_choosePRoot (L := L) p hp) x

/-- 延拓后的映射仍满足 `R(x)^p=x`。 -/
theorem completionPRoot_pow (hp : 0 < p) (x : Completion L) :
    completionPRoot p hp x ^ p = x := by
  refine Completion.induction_on x
    (isClosed_eq (continuous_id.pow p |>.comp Completion.continuous_map) continuous_id) ?_
  · intro a
    rw [completionPRoot_coe p hp]
    have hpow : (↑(choosePRoot p hp a ^ p) : Completion L) =
        (↑(choosePRoot p hp a) : Completion L) ^ p :=
      map_pow (UniformSpace.Completion.coeRingHom : L →+* Completion L) _ p
    rw [← hpow, choosePRoot_pow p hp a]

/-- `carlitzCInf F` 上的具体 p 次根映射。 -/
noncomputable def carlitzCInfPRoot (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 0 < p) :
    carlitzCInf F → carlitzCInf F := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : Valued (AlgebraicClosure (LaurentSeries F))
      (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  exact completionPRoot (L := AlgebraicClosure (LaurentSeries F)) p hp

theorem carlitzCInfPRoot_pow (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 0 < p) (x : carlitzCInf F) :
    carlitzCInfPRoot F p hp x ^ p = x := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : Valued (AlgebraicClosure (LaurentSeries F))
      (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  exact completionPRoot_pow (L := AlgebraicClosure (LaurentSeries F)) p hp x

/-- `C∞` 在正特征下是 perfect field（但这里不声称它已经代数闭）。 -/
noncomputable instance carlitzCInf_perfectRing (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] : PerfectRing (carlitzCInf F) p := by
  haveI : ExpChar (carlitzCInf F) p := ExpChar.prime Fact.out
  apply PerfectRing.ofSurjective
  intro x
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  exact ⟨carlitzCInfPRoot F p hp x, carlitzCInfPRoot_pow F p hp x⟩

end Completion
end Positive
end FormalDerivativeSchanuel
