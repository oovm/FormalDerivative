import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Perfect

/-!
# Pellarin 的最小次数下降

若 `Σ_i d_i(t) y_i + d_0(t)=0`，且 `D y_i=0`、`D t=1`，则求导得到

`Σ_i d_i'(t) y_i + d_0'(t)=0`.

只要某个 `d_i'≠0`，新关系仍非平凡，而所有多项式系数的最大次数严格下降。
若所有 `d_i'=0`，正特征说明这些多项式都是 `t^p` 的展开；在 perfect 常数域上
它们实际上是 p 次幂，可以对整个关系取 p 次根，降低根次数 `g`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinDegreeDescent

open Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 多项式系数向量的最大次数。 -/
noncomputable def maxDegree (d : ι → F[X]) : ℕ :=
  Finset.sup Finset.univ (fun i => (d i).natDegree)

theorem natDegree_le_maxDegree (d : ι → F[X]) (i : ι) :
    (d i).natDegree ≤ maxDegree d :=
  Finset.le_sup (f := fun j => (d j).natDegree) (Finset.mem_univ i)

/-- 正特征下的两个分支：或者可求导降次，或者所有系数都是 `t^p` 的多项式。 -/
theorem derivative_branch (d : ι → F[X]) :
    (∃ i, derivative (d i) ≠ 0) ∨ (∀ i, derivative (d i) = 0) := by
  by_cases h : ∃ i, derivative (d i) ≠ 0
  · exact Or.inl h
  · exact Or.inr fun i => by simpa using not_exists.mp h i

/-- 求导后次数严格低于原最大次数。 -/
theorem maxDegree_derivative_lt (d : ι → F[X])
    (hex : ∃ i, derivative (d i) ≠ 0) :
    maxDegree (fun i => derivative (d i)) < maxDegree d := by
  rcases hex with ⟨i0, hi0⟩
  have hpos : (d i0).natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, derivative_C] at hi0
    exact hi0 rfl
  have hmaxpos : 0 < maxDegree d :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (natDegree_le_maxDegree d i0)
  let M := maxDegree d
  have hM : 0 < M := hmaxpos
  have hbound : ∀ i, (derivative (d i)).natDegree < M := by
    intro i
    by_cases hi : (d i).natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hi, derivative_C, natDegree_zero]
      exact hM
    · exact (natDegree_derivative_lt hi).trans_le (natDegree_le_maxDegree d i)
  exact Finset.sup_lt_iff hM |>.mpr fun i _ => hbound i

/-- 对系数多项式求导并使用 `D y_i=0`、`D t=1`。 -/
theorem derive_relation (D : Derivation F K K) (t : K)
    (ht : D t = 1) (y : ι → K) (hy : ∀ i, D (y i) = 0)
    (d : ι → F[X]) (d₀ : F[X])
    (h : ∑ i, aeval t (d i) * y i + aeval t d₀ = 0) :
    ∑ i, aeval t (derivative (d i)) * y i + aeval t (derivative d₀) = 0 := by
  have hD := congrArg D h
  rw [map_add, map_sum] at hD
  have hterm (p : F[X]) (z : K) (hz : D z = 0) :
      D (aeval t p * z) = aeval t (derivative p) * z := by
    rw [D.leibniz, hz, smul_zero, zero_add]
    rw [Derivation.comp_aeval_eq t D p, ht]
    simp only [smul_eq_mul, mul_one]
    ring
  have hconst : D (aeval t d₀) = aeval t (derivative d₀) := by
    have hz : D (1 : K) = 0 := D.map_one_eq_zero
    have := hterm d₀ 1 hz
    simpa using this
  rw [hconst] at hD
  rw [show ∑ i, D (aeval t (d i) * y i) =
      ∑ i, aeval t (derivative (d i)) * y i from
    Finset.sum_congr rfl fun i _ => hterm (d i) (y i) (hy i)] at hD
  simpa only [map_zero] using hD

section PositiveCharacteristic

variable (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectField F]

/-- 导数为零的多项式在 perfect 常数域上是 p 次幂。 -/
theorem eq_pow_of_derivative_eq_zero {d : F[X]} (hd : derivative d = 0) :
    ∃ e : F[X], d = e ^ p := by
  let c : F[X] := contract p d
  have hc : expand F p c = d := expand_contract' p hd
  haveI : PerfectRing F p := PerfectField.toPerfectRing (K := F) p
  have hsurj : Function.Surjective (frobenius F p) :=
    (PerfectRing.bijective_frobenius (R := F) (p := p)).2
  obtain ⟨e0, he0⟩ := Polynomial.map_surjective (frobenius F p) hsurj c
  refine ⟨e0, ?_⟩
  rw [← hc, ← he0, ← map_frobenius_expand, map_expand]

/-- 对整关系取 p 次根：若所有系数都是 p 次幂，则得到低一根次数的关系。
目标函数 `z_i` 必须满足 `z_i^p=y_i`；多项式仍在同一个 `t` 求值。 -/
theorem derive_pow_root_relation [CharP K p] (t : K) (y z : ι → K)
    (hy : ∀ i, z i ^ p = y i)
    (d e : ι → F[X]) (d₀ e₀ : F[X])
    (hd : ∀ i, d i = e i ^ p) (hd₀ : d₀ = e₀ ^ p)
    (h : ∑ i, aeval t (d i) * y i + aeval t d₀ = 0) :
    ∑ i, aeval t (e i) * z i + aeval t e₀ = 0 := by
  have heval (e : F[X]) : aeval t (e ^ p) = aeval t e ^ p := map_pow _ e p
  have hpow : (∑ i, aeval t (e i) * z i + aeval t e₀) ^ p = 0 := by
    rw [add_pow_expChar]
    have hsum : (∑ i, aeval t (e i) * z i) ^ p =
        ∑ i, (aeval t (e i) * z i) ^ p := by
      simpa only [pow_one] using sum_pow_char_pow (R := K) p 1 Finset.univ
        (fun i => aeval t (e i) * z i)
    rw [hsum]
    have hpowterm (i : ι) : (aeval t (e i) * z i) ^ p = aeval t (d i) * y i := by
      rw [mul_pow, hy i, ← heval (e i), ← hd i]
    have hpowconst : aeval t e₀ ^ p = aeval t d₀ := by
      rw [← heval e₀, ← hd₀]
    rw [Finset.sum_congr rfl fun i _ => hpowterm i, hpowconst]
    exact h
  exact eq_zero_of_pow_eq_zero hpow

end PositiveCharacteristic

end PellarinDegreeDescent
end Positive
end FormalDerivativeSchanuel
