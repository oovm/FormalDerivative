import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 有限域上不可约多项式的 Frobenius 轨道

设 $k$ 为有限域、$L/k$ 为域扩张、$P\in k[X]$ 首一不可约、$\alpha\in L$ 为 $P$ 的根。
本模块证明判别式奇偶接口的 (ii) 步的算术核心：

* `aeval_frobenius_of_aeval_eq_zero`：Frobenius $x\mapsto x^{|k|}$ 把 $P$ 的根送到根；
* `natDegree_dvd_of_root_pow_eq_self`：若 $\alpha^{q^d}=\alpha$，则 $\deg P\mid d$；
* `frobenius_orbit_injective`：$\alpha,\alpha^q,\dots,\alpha^{q^{n-1}}$（$n=\deg P$）两两不同。

于是不可约多项式的 $n$ 个根被 Frobenius 排成一个循环，供
`not_isSquare_of_vandermonde_cycle` 使用。
-/

namespace FormalDerivativeParity

open Polynomial

variable {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L]

/-- **Frobenius 把根送到根**：$P(\alpha)=0\Rightarrow P(\alpha^{q})=0$，$q=|k|$。 -/
theorem aeval_frobenius_of_aeval_eq_zero {P : k[X]} {x : L}
    (hx : aeval x P = 0) : aeval (x ^ Nat.card k) P = 0 := by
  have h := aeval_algHom_apply (FiniteField.frobeniusAlgHom k L) x P
  rw [hx, map_zero] at h
  have hcoef : FiniteField.frobeniusAlgHom k L x = x ^ Nat.card k := by
    rw [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card]
  rwa [hcoef] at h

/-- **Frobenius 迭代把根送到根**：$P(\alpha)=0\Rightarrow P(\alpha^{q^i})=0$。 -/
theorem aeval_frobenius_iterate_of_aeval_eq_zero {P : k[X]} {x : L}
    (hx : aeval x P = 0) (i : ℕ) : aeval (x ^ (Nat.card k ^ i)) P = 0 := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
      have h := aeval_frobenius_of_aeval_eq_zero ih
      rw [← pow_mul, ← pow_succ] at h
      exact h

/-- **轨道周期整除次数**：首一不可约 $P$ 的根 $\alpha$ 若满足 $\alpha^{q^d}=\alpha$，
则 $\deg P\mid d$。证明用 $\deg P$ 与 `natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`。 -/
theorem natDegree_dvd_of_root_pow_eq_self {P : k[X]} (hP : Irreducible P)
    (hPmonic : P.Monic) {α : L} (hroot : aeval α P = 0) {d : ℕ}
    (hfix : α ^ (Nat.card k ^ d) = α) : P.natDegree ∣ d := by
  have hmin : P = minpoly k α := minpoly.eq_of_irreducible_of_monic hP hroot hPmonic
  have hdvd : P ∣ X ^ (Nat.card k ^ d) - X := by
    rw [hmin]
    refine minpoly.dvd (A := k) (x := α) ?_
    have hfix' : α ^ (Fintype.card k ^ d) = α := by
      rw [← Nat.card_eq_fintype_card]
      exact hfix
    simp [hfix']
  exact hP.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd

/-- **Frobenius 轨道无重复**：首一不可约 $P$（次数 $n$）的根 $\alpha$ 满足
$\alpha^{q^i}$（$i<n$）两两不同。若 $\alpha^{q^i}=\alpha^{q^j}$（$i<j$），
令 $d=j-i$，则 $\beta=\alpha^{q^i}$ 是根且 $\beta^{q^d}=\beta$，
由 `natDegree_dvd_of_root_pow_eq_self` 得 $n\mid d$，与 $0<d<n$ 矛盾。 -/
theorem frobenius_orbit_injective {P : k[X]} (hP : Irreducible P) (hPmonic : P.Monic)
    {α : L} (hroot : aeval α P = 0) :
    Function.Injective fun i : Fin P.natDegree => α ^ (Nat.card k ^ (i : ℕ)) := by
  have hroot' : ∀ t : ℕ, aeval (α ^ (Nat.card k ^ t)) P = 0 :=
    fun t => aeval_frobenius_iterate_of_aeval_eq_zero hroot t
  have hkey : ∀ {i j : Fin P.natDegree}, (i : ℕ) < (j : ℕ) →
      α ^ (Nat.card k ^ (i : ℕ)) = α ^ (Nat.card k ^ (j : ℕ)) → False := by
    intro i j hij heq
    set d : ℕ := (j : ℕ) - (i : ℕ) with hd
    have hdpos : 0 < d := Nat.sub_pos_of_lt hij
    have hdlt : d < P.natDegree := by
      have := j.isLt
      omega
    have hfix : (α ^ (Nat.card k ^ (i : ℕ))) ^ (Nat.card k ^ d) =
        α ^ (Nat.card k ^ (i : ℕ)) := by
      rw [← pow_mul, ← pow_add, show (i : ℕ) + d = (j : ℕ) from by omega]
      exact heq.symm
    have hdvd : P.natDegree ∣ d :=
      natDegree_dvd_of_root_pow_eq_self hP hPmonic (hroot' (i : ℕ)) hfix
    have := Nat.le_of_dvd hdpos hdvd
    omega
  intro i j hij
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · exact absurd hij (hkey hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (hkey hgt)

end FormalDerivativeParity
