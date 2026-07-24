import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Basic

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

/-- 任意导子在特征 `p` 中杀死 `p` 次幂。 -/
theorem derivation_pow_eq_zero [CharP K p] (D : Derivation F K K) (z : K) :
    D (z ^ p) = 0 := by
  rw [D.leibniz_pow]
  simp only [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- 若所有变量系数的导数为零，则对整个关系求导迫使常数项导数也为零。 -/
theorem derivative_constant_eq_zero_of_all_derivative_eq_zero
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (htinj : Function.Injective (aeval (R := F) t)) (y : ι → K)
    (hy : ∀ i, D (y i) = 0) (d : ι → F[X]) (d₀ : F[X])
    (hd : ∀ i, derivative (d i) = 0)
    (h : ∑ i, aeval t (d i) * y i + aeval t d₀ = 0) :
    derivative d₀ = 0 := by
  have h' := derive_relation D t ht y hy d d₀ h
  have hzero : aeval t (derivative d₀) = 0 := by
    simpa only [hd, aeval_zero, zero_mul, Finset.sum_const_zero, zero_add] using h'
  apply htinj
  simpa using hzero

/-- 若关系中某个变量系数的导数非零，则求导给出次数严格更小的非平凡关系。 -/
theorem exists_lower_degree_relation_of_derivative_ne_zero
    (D : Derivation F K K) (t : K) (ht : D t = 1) (Y : ι → K)
    (hyD : ∀ i, D (Y i) = 0) (d : ι → F[X]) (d₀ : F[X])
    (hrel : ∑ i, aeval t (d i) * Y i + aeval t d₀ = 0)
    (hex : ∃ i, derivative (d i) ≠ 0) :
    ∃ e : ι → F[X], ∃ e₀ : F[X],
      (∑ i, aeval t (e i) * Y i + aeval t e₀ = 0) ∧
      (∃ i, e i ≠ 0) ∧ maxDegree e < maxDegree d := by
  refine ⟨fun i => derivative (d i), derivative d₀,
    derive_relation D t ht Y hyD d d₀ hrel, hex, maxDegree_derivative_lt d hex⟩

/-- 最小次数的非平凡关系不能有任何非常数变量系数：否则求导会给出更小的关系。 -/
theorem derivative_eq_zero_of_minimal_degree
    (D : Derivation F K K) (t : K) (ht : D t = 1) (Y : ι → K)
    (hyD : ∀ i, D (Y i) = 0) (d : ι → F[X]) (d₀ : F[X])
    (hrel : ∑ i, aeval t (d i) * Y i + aeval t d₀ = 0)
    (_hne : ∃ i, d i ≠ 0)
    (hmin : ∀ e : ι → F[X], ∀ e₀ : F[X],
      (∑ i, aeval t (e i) * Y i + aeval t e₀ = 0) →
      (∃ i, e i ≠ 0) → maxDegree d ≤ maxDegree e) :
    ∀ i, derivative (d i) = 0 := by
  intro i
  by_contra hdi
  have hex : ∃ j, derivative (d j) ≠ 0 := ⟨i, hdi⟩
  obtain ⟨e, e₀, herel, hene, hlt⟩ :=
    exists_lower_degree_relation_of_derivative_ne_zero D t ht Y hyD d d₀ hrel hex
  exact (not_le.mpr hlt) (hmin e e₀ herel hene)

/-- 关系的第 `g` 个 Frobenius 层：`y_i^{p^g}`。 -/
def powLayer (p g : ℕ) (y : ι → K) : ι → K :=
  fun i => y i ^ (p ^ g)

/-- 固定 Frobenius 层内的次数下降：有限次求导后得到同一层的非平凡关系，
且所有变量系数的导数均为零；最大次数不增加。 -/
theorem exists_derivative_zero_relation [CharP K p]
    (D : Derivation F K K) (t : K) (ht : D t = 1) (Y : ι → K)
    (hyD : ∀ i, D (Y i) = 0) (M : ℕ) :
    ∀ (d : ι → F[X]) (d₀ : F[X]), maxDegree d ≤ M →
      (∑ i, aeval t (d i) * Y i + aeval t d₀ = 0) →
      (∃ i, d i ≠ 0) →
      ∃ (e : ι → F[X]) (e₀ : F[X]),
        (∑ i, aeval t (e i) * Y i + aeval t e₀ = 0) ∧
          (∃ i, e i ≠ 0) ∧ (∀ i, derivative (e i) = 0) ∧
            maxDegree e ≤ M := by
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
      intro d d₀ hdeg hrel hne
      rcases derivative_branch d with hex | hall
      · let d' : ι → F[X] := fun i => derivative (d i)
        have hrel' := derive_relation D t ht Y hyD d d₀ hrel
        have hlt : maxDegree d' < maxDegree d := maxDegree_derivative_lt d hex
        have hltM : maxDegree d' < M := lt_of_lt_of_le hlt hdeg
        obtain ⟨i, hi⟩ := hex
        have hne' : ∃ i, d' i ≠ 0 := ⟨i, hi⟩
        obtain ⟨e, e₀, herel, hene, hder, hle⟩ :=
          ihM (maxDegree d') hltM d' (derivative d₀) le_rfl hrel' hne'
        exact ⟨e, e₀, herel, hene, hder, le_trans hle (Nat.le_of_lt hltM)⟩
      · exact ⟨d, d₀, hrel, hne, hall, hdeg⟩

/-- **跨层 `g=0` 下降**：从任意 `p^g` 层的非平凡多项式系数关系出发，
经过同层求导降次与全部导数为零时的 p 次根提取，得到 `g=0` 层的关系。
每一步都保持某个变量系数非零；常数项也在 perfect 常数域上同步取根。 -/
theorem exists_zero_layer_relation_of_pow_layer_relation [CharP K p]
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (htinj : Function.Injective (aeval (R := F) t)) (y : ι → K) :
    ∀ (g : ℕ) (d : ι → F[X]) (d₀ : F[X]),
      (∑ i, aeval t (d i) * powLayer p g y i + aeval t d₀ = 0) →
      (∃ i, d i ≠ 0) →
      ∃ (e : ι → F[X]) (e₀ : F[X]),
        (∑ i, aeval t (e i) * y i + aeval t e₀ = 0) ∧
          ∃ i, e i ≠ 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro g
  induction g with
  | zero =>
      intro d d₀ h hne
      refine ⟨d, d₀, ?_, hne⟩
      simpa only [powLayer, pow_zero, pow_one] using h
  | succ g ih =>
      intro d d₀ hrel hne
      let Y : ι → K := powLayer p (g + 1) y
      have hYpow (i : ι) : Y i = (powLayer p g y i) ^ p := by
        change y i ^ (p ^ (g + 1)) = (y i ^ (p ^ g)) ^ p
        rw [← pow_mul, pow_succ]
      have hyD : ∀ i, D (Y i) = 0 := by
        intro i
        rw [hYpow i]
        exact derivation_pow_eq_zero p D (powLayer p g y i)
      have hYrel : ∑ i, aeval t (d i) * Y i + aeval t d₀ = 0 := hrel
      obtain ⟨d', d₀', hrel', hne', hall, -⟩ :=
        exists_derivative_zero_relation p D t ht Y hyD (maxDegree d)
          d d₀ le_rfl hYrel hne
      have hd₀ : derivative d₀' = 0 :=
        derivative_constant_eq_zero_of_all_derivative_eq_zero
          D t ht htinj Y hyD d' d₀' hall hrel'
      choose e he using fun i => eq_pow_of_derivative_eq_zero p (hall i)
      obtain ⟨e₀, he₀⟩ := eq_pow_of_derivative_eq_zero p hd₀
      have hyroot (i : ι) : (powLayer p g y i) ^ p = Y i := (hYpow i).symm
      have hroot : ∑ i, aeval t (e i) * powLayer p g y i + aeval t e₀ = 0 :=
        derive_pow_root_relation p t Y (powLayer p g y) hyroot
          d' e d₀' e₀ he he₀ hrel'
      obtain ⟨i, hi⟩ := hne'
      have hne'' : ∃ i, e i ≠ 0 := by
        refine ⟨i, fun hEi => hi ?_⟩
        rw [he i, hEi, zero_pow hp0]
      exact ih e e₀ hroot hne''

/-- 超越变量 `t` 的多项式求值自动单射。 -/
theorem aeval_injective_of_transcendental (t : K) (ht : Transcendental F t) :
    Function.Injective (aeval (R := F) t) :=
  transcendental_iff_injective.mp ht

/-- 常数项为有理函数时的 `g=0` 下降。先用其多项式分母乘整个关系，
再应用多项式常数项版本；因此输出仍可有公共分母，但变量系数保持非零。 -/
theorem exists_zero_layer_relation_of_quotient_constant [CharP K p]
    (D : Derivation F K K) (t : K) (htD : D t = 1)
    (htinj : Function.Injective (aeval (R := F) t)) (y : ι → K)
    (g : ℕ) (d : ι → F[X]) (r s : F[X]) (hs : s ≠ 0)
    (h : ∑ i, aeval t (d i) * powLayer p g y i +
        aeval t r / aeval t s = 0)
    (hne : ∃ i, d i ≠ 0) :
    ∃ (e : ι → F[X]) (e₀ : F[X]),
      (∑ i, aeval t (e i) * y i + aeval t e₀ = 0) ∧ ∃ i, e i ≠ 0 := by
  have hsT : aeval t s ≠ 0 := by
    intro hzero
    exact hs (htinj (by simpa using hzero))
  have hmul : aeval t s * (∑ i, aeval t (d i) * powLayer p g y i) +
      aeval t r = 0 := by
    calc
      aeval t s * (∑ i, aeval t (d i) * powLayer p g y i) + aeval t r =
          aeval t s * (∑ i, aeval t (d i) * powLayer p g y i +
            aeval t r / aeval t s) := by field_simp [hsT]
      _ = 0 := by rw [h, mul_zero]
  have hclear : ∑ i, aeval t (s * d i) * powLayer p g y i +
      aeval t r = 0 := by
    have hsum : aeval t s * (∑ i, aeval t (d i) * powLayer p g y i) =
        ∑ i, aeval t (s * d i) * powLayer p g y i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    rw [hsum] at hmul
    exact hmul
  obtain ⟨i, hi⟩ := hne
  have hne' : ∃ i, s * d i ≠ 0 := ⟨i, mul_ne_zero hs hi⟩
  exact exists_zero_layer_relation_of_pow_layer_relation p D t htD htinj y g
    (fun j => s * d j) r hclear hne'

/-- 有理常数项且 `t` 超越时的直接调用形式。 -/
theorem exists_zero_layer_relation_of_quotient_transcendental [CharP K p]
    (D : Derivation F K K) (t : K) (htD : D t = 1) (ht : Transcendental F t)
    (y : ι → K) (g : ℕ) (d : ι → F[X]) (r s : F[X]) (hs : s ≠ 0)
    (h : ∑ i, aeval t (d i) * powLayer p g y i +
        aeval t r / aeval t s = 0)
    (hne : ∃ i, d i ≠ 0) :
    ∃ (e : ι → F[X]) (e₀ : F[X]),
      (∑ i, aeval t (e i) * y i + aeval t e₀ = 0) ∧ ∃ i, e i ≠ 0 :=
  exists_zero_layer_relation_of_quotient_constant p D t htD
    (aeval_injective_of_transcendental t ht) y g d r s hs h hne

/-- 文献中 `g=0` 下降的常用调用形式：`t` 超越时无需额外单射前提。 -/
theorem exists_zero_layer_relation_of_transcendental [CharP K p]
    (D : Derivation F K K) (t : K) (htD : D t = 1) (ht : Transcendental F t)
    (y : ι → K) (g : ℕ) (d : ι → F[X]) (d₀ : F[X])
    (h : ∑ i, aeval t (d i) * powLayer p g y i + aeval t d₀ = 0)
    (hne : ∃ i, d i ≠ 0) :
    ∃ (e : ι → F[X]) (e₀ : F[X]),
      (∑ i, aeval t (e i) * y i + aeval t e₀ = 0) ∧ ∃ i, e i ≠ 0 :=
  exists_zero_layer_relation_of_pow_layer_relation p D t htD
    (aeval_injective_of_transcendental t ht) y g d d₀ h hne

end PositiveCharacteristic

end PellarinDegreeDescent
end Positive
end FormalDerivativeSchanuel
