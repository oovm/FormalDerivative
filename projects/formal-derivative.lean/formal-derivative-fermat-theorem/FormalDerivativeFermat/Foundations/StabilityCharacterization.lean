import FormalDerivativeFermat.Foundations.EulerRelation
import Mathlib.Algebra.Group.Finsupp

/-!
# 费马关系理想稳定的权重刻画

`EulerRelation.lean` 证明了：等权重 `λ` 时 `δ_λ(R) = n λ • R`，因此费马关系理想
对任意 `λ` 稳定。本文件证明反方向：在无零因子交换环上，若 `n ≠ 0` 且 `(n : R) ≠ 0`，
则稳定性迫使三个权重相等。

证明只用系数提取。关系 `R = x^n + y^n - z^n` 的三个单项式互不相同：
乘以任意 `h` 后，在 `x^n`、`y^n` 处的系数都是 `h` 在 `1` 处的系数，在 `z^n` 处是
它的相反数；而 `δ(R)` 在这三处的系数分别是 `n α_0`、`n α_1`、`-n α_2`。
稳定性给出 `δ(R) = h R`，比较系数并用 `(n : R) ≠ 0` 消去，得到
`α_0 = α_1 = α_2`。

因此相容性在 F₁ 关系层只允许“整体缩放”的权重方向，不产生非退化信息。
要排除解必须离开关系理想，这正是 Wronskian 链所做的事。
-/

namespace FormalDerivative

namespace FermatF1

open MonoidAlgebra

variable {R : Type*} [CommRing R]

/-- 单项式基向量 `x_i^n`，即指数向量 `n e_i`。 -/
noncomputable def monomial (i : Fin 3) (n : ℕ) : Exp :=
  Multiplicative.ofAdd (Finsupp.single i n)

/-- 变量幂等于对应的单项式基向量。 -/
theorem var_pow (i : Fin 3) (n : ℕ) :
    var (R := R) i ^ n = MonoidAlgebra.single (monomial i n) 1 := by
  induction n with
  | zero => simp [monomial, MonoidAlgebra.one_def]
  | succ n ih =>
      rw [pow_succ, ih]
      unfold var monomial
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      rw [← ofAdd_add, ← Finsupp.single_add]

/-- 单项式在自身位置上的系数。 -/
theorem coeff_single_self (m : Exp) (r : R) :
    (MonoidAlgebra.single m r).coeff m = r := by
  simp

/-- 单项式在其它位置上的系数为零。 -/
theorem coeff_single_of_ne {m m' : Exp} (h : m ≠ m') (r : R) :
    (MonoidAlgebra.single m r).coeff m' = 0 := by
  simpa using Finsupp.single_eq_of_ne (Ne.symm h)

/-- 不同指数对应的单项式不同（`n ≠ 0`）。 -/
theorem monomial_ne {i j : Fin 3} (hij : i ≠ j) {n : ℕ} (hn : n ≠ 0) :
    monomial i n ≠ monomial j n := by
  intro h
  have h' : (Finsupp.single i n : Fin 3 →₀ ℕ) = Finsupp.single j n := by
    simpa [monomial] using congrArg Multiplicative.toAdd h
  rcases (Finsupp.single_eq_single_iff i j n n).mp h' with ⟨hij', _⟩ | ⟨hn0, _⟩
  · exact hij hij'
  · exact hn hn0

/-- 对角项：`h` 乘以单项式在自身位置的系数是 `h` 在 `1` 处的系数。 -/
theorem mul_single_monomial_coeff_self (i : Fin 3) (n : ℕ)
    (h : MonoidAlgebra R Exp) :
    (h * MonoidAlgebra.single (monomial i n) 1).coeff (monomial i n) = h.coeff 1 := by
  have := MonoidAlgebra.coeff_mul_single_mul h 1 (monomial i n) 1
  simpa using this

/-- 非对角项：`h` 乘以另一个单项式在当前单项式位置的系数为零。 -/
theorem mul_single_monomial_coeff_of_ne {i j : Fin 3} (hij : i ≠ j) {n : ℕ}
    (hn : n ≠ 0) (h : MonoidAlgebra R Exp) :
    (h * MonoidAlgebra.single (monomial j n) 1).coeff (monomial i n) = 0 := by
  rw [MonoidAlgebra.coeff_mul_single_of_forall_mul_ne]
  intro d hd
  have hcoord : d.toAdd j + n = (Finsupp.single i n) j := by
    simpa [monomial] using congrArg (fun e : Exp => e.toAdd j) hd
  rw [Finsupp.single_eq_of_ne (Ne.symm hij)] at hcoord
  omega

/-- 单项式乘法在任意位置的系数：只有 `j = i` 的项贡献 `h` 在 `1` 处的系数。 -/
theorem coeff_mul_single_monomial (h : MonoidAlgebra R Exp) {n : ℕ} (hn : n ≠ 0)
    (j i : Fin 3) :
    (h * MonoidAlgebra.single (monomial j n) 1).coeff (monomial i n) =
      if i = j then h.coeff 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact mul_single_monomial_coeff_self i n h
  · rw [ite_eq_right hij]
    exact mul_single_monomial_coeff_of_ne hij hn h

/-- 乘积 `h * R` 在三个单项式位置的系数。 -/
theorem coeff_mul_fermatRelation (h : MonoidAlgebra R Exp) {n : ℕ} (hn : n ≠ 0)
    (i : Fin 3) :
    (h * fermatRelation (R := R) n).coeff (monomial i n) =
      if i = 2 then -h.coeff 1 else h.coeff 1 := by
  rw [fermatRelation, var_pow, var_pow, var_pow]
  rw [mul_sub, mul_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add,
    Finsupp.sub_apply, Finsupp.add_apply]
  rw [coeff_mul_single_monomial h hn 0 i, coeff_mul_single_monomial h hn 1 i,
    coeff_mul_single_monomial h hn 2 i]
  fin_cases i <;> simp

/-- `δ(x_i^n)` 在自身单项式位置的系数：`n α_i`。 -/
theorem coeff_delta_pow_self (α : Fin 3 → R) (i : Fin 3) (n : ℕ) :
    (delta α (var (R := R) i ^ n)).coeff (monomial i n) = (n : R) * α i := by
  rw [delta_pow_eq, var_pow, MonoidAlgebra.smul_single', mul_one, coeff_single_self]

/-- `δ(x_j^n)` 在其它单项式位置的系数为零。 -/
theorem coeff_delta_pow_of_ne (α : Fin 3 → R) {i j : Fin 3} (hij : j ≠ i) {n : ℕ}
    (hn : n ≠ 0) :
    (delta α (var (R := R) j ^ n)).coeff (monomial i n) = 0 := by
  rw [delta_pow_eq, var_pow, MonoidAlgebra.smul_single', mul_one]
  exact coeff_single_of_ne (monomial_ne hij hn) _

/-- `δ(x_j^n)` 在任意位置的系数：只有 `j = i` 的项贡献 `n α_j`。 -/
theorem coeff_delta_pow_eq (α : Fin 3 → R) (j : Fin 3) {n : ℕ} (hn : n ≠ 0)
    (i : Fin 3) :
    (delta α (var (R := R) j ^ n)).coeff (monomial i n) =
      if i = j then (n : R) * α j else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact coeff_delta_pow_self α i n
  · rw [ite_eq_right hij]
    exact coeff_delta_pow_of_ne α (Ne.symm hij) hn

/-- 形式导数 `δ(R)` 在三个单项式位置的系数。 -/
theorem coeff_delta_fermatRelation (α : Fin 3 → R) {n : ℕ} (hn : n ≠ 0)
    (i : Fin 3) :
    (delta α (fermatRelation (R := R) n)).coeff (monomial i n) =
      if i = 2 then -((n : R) * α 2) else (n : R) * α i := by
  rw [fermatRelation, map_sub, map_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add,
    Finsupp.sub_apply, Finsupp.add_apply]
  rw [coeff_delta_pow_eq α 0 hn i, coeff_delta_pow_eq α 1 hn i,
    coeff_delta_pow_eq α 2 hn i]
  fin_cases i <;> simp

/-- 关系理想稳定的权重刻画：稳定当且仅当三个权重相等。

反向（等权重给出稳定）见 `fermatRelation_stable`；正向用系数提取。 -/
theorem fermatRelation_stable_iff_equal_weights [NoZeroDivisors R] {n : ℕ} (hn : n ≠ 0)
    (hnR : (n : R) ≠ 0) (α : Fin 3 → R) :
    IdealStable (fun f => delta α f) (Ideal.span {fermatRelation (R := R) n}) ↔
      α 0 = α 1 ∧ α 1 = α 2 := by
  constructor
  · intro hstab
    have hmem : delta α (fermatRelation (R := R) n) ∈
        Ideal.span {fermatRelation (R := R) n} :=
      hstab _ (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨h, hh⟩ := hmem
    rw [mul_comm] at hh
    have h0 : (n : R) * α 0 = h.coeff 1 := by
      have := congrArg (fun f => f.coeff (monomial 0 n)) hh
      rw [coeff_mul_fermatRelation h hn 0,
        coeff_delta_fermatRelation α hn 0] at this
      simpa using this
    have h1 : (n : R) * α 1 = h.coeff 1 := by
      have := congrArg (fun f => f.coeff (monomial 1 n)) hh
      rw [coeff_mul_fermatRelation h hn 1,
        coeff_delta_fermatRelation α hn 1] at this
      simpa using this
    have h2 : (n : R) * α 2 = h.coeff 1 := by
      have := congrArg (fun f => f.coeff (monomial 2 n)) hh
      rw [coeff_mul_fermatRelation h hn 2,
        coeff_delta_fermatRelation α hn 2] at this
      simpa using this
    exact ⟨mul_left_cancel₀ hnR (by rw [h0, h1]),
      mul_left_cancel₀ hnR (by rw [h1, h2])⟩
  · rintro ⟨h01, h12⟩
    have hconst : ∀ i : Fin 3, α i = α 0 := by
      intro i
      fin_cases i
      · rfl
      · exact h01.symm
      · exact h12.symm.trans h01.symm
    have hw : linearWeight α = linearWeight (fun _ : Fin 3 => α 0) := by
      funext e
      simp only [linearWeight, hconst]
    have hdelta : delta α = delta (fun _ : Fin 3 => α 0) := by
      unfold delta
      rw [hw]
    rw [hdelta]
    exact fermatRelation_stable n (α 0)

/-- 特征零域上的特化：稳定性等价于三个权重相等。 -/
theorem fermatRelation_stable_iff_equal_weights_of_charZero {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : n ≠ 0) (α : Fin 3 → K) :
    IdealStable (fun f => delta α f) (Ideal.span {fermatRelation (R := K) n}) ↔
      α 0 = α 1 ∧ α 1 = α 2 :=
  fermatRelation_stable_iff_equal_weights hn (Nat.cast_ne_zero.mpr hn) α

/-- `n = 0` 时关系退化为 `1`，理想是全集，任意权重都稳定：`n ≠ 0` 不可去掉。 -/
theorem fermatRelation_stable_zero (α : Fin 3 → R) :
    IdealStable (fun f => delta α f) (Ideal.span {fermatRelation (R := R) 0}) := by
  have h : fermatRelation (R := R) 0 = 1 := by
    simp [fermatRelation]
  rw [h, Ideal.span_singleton_one]
  intro x _
  exact Submodule.mem_top

end FermatF1

end FormalDerivative
