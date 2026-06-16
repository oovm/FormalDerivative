import FormalDerivativeRiemann.KummerWeightGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 分量的循环卷积乘法（逻辑块 S61）

`u=Σ_{i<m}u_i y^i`、`v=Σ_{j<m}v_j y^j` 在 `y^m=D` 下相乘时，
输出第 `r` 列为所有满足 `(i+j)%m=r` 的项

`D^((i+j)/m)u_i v_j`

之和。本文件证明：若每个输入列的权重至多 `t`（分别地 `s`），
则乘积的每一列权重至多 `t+s`。这是一般 `m` 参数空间
`ParamM` 在乘法/Frobenius 下保持预算所需的基本次可加性。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- `m` 分量函数 `Σ A_i(X)y^i`。 -/
structure CFuncM (m : ℕ) (D : F[X]) where
  A : Fin m → F[X]

/-- 循环卷积乘积的第 `r` 列。 -/
noncomputable def mulMColumn (m : ℕ) (D : F[X]) (u v : Fin m → F[X]) (r : Fin m) : F[X] :=
  ∑ p ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p => (p.1.val + p.2.val) % m = r.val)),
    D ^ ((p.1.val + p.2.val) / m) * u p.1 * v p.2

/-- 循环卷积乘积。 -/
noncomputable def mulM (m : ℕ) (D : F[X]) (u v : CFuncM m D) : CFuncM m D where
  A r := mulMColumn m D u.A v.A r

/-- **输出列的权重次可加**：输入各列权重分别不超过 `t`、`s` 时，
`r·d+m·deg((uv)_r)≤t+s`。 -/
theorem kummerWeight_mulMColumn_le {m d t s : ℕ} {D : F[X]}
    (hD : D.natDegree ≤ d) (u v : Fin m → F[X])
    (hu : ∀ i : Fin m, kummerWeight d m i.val (u i) ≤ t)
    (hv : ∀ j : Fin m, kummerWeight d m j.val (v j) ≤ s) (r : Fin m) :
    kummerWeight d m r.val (mulMColumn m D u v r) ≤ t + s := by
  classical
  have hrd : r.val * d ≤ t := by
    have h := hu r
    unfold kummerWeight at h
    omega
  have hT : r.val * d ≤ t + s := by omega
  let N := (t + s - r.val * d) / m
  have hcomp : r.val * d + (t + s - r.val * d) = t + s := Nat.add_sub_of_le hT
  have hN : r.val * d + m * N ≤ t + s := by
    dsimp only [N]
    by_cases hm : m = 0
    · subst m
      exact absurd r.isLt (by omega)
    · have hdiv := Nat.div_mul_le_self (t + s - r.val * d) m
      have hdiv' : m * ((t + s - r.val * d) / m) ≤ t + s - r.val * d := by
        simpa [Nat.mul_comm] using hdiv
      calc
        r.val * d + m * ((t + s - r.val * d) / m)
            ≤ r.val * d + (t + s - r.val * d) := Nat.add_le_add_left hdiv' _
        _ = t + s := hcomp
  have hterm : ∀ p ∈ ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p => (p.1.val + p.2.val) % m = r.val)),
      (D ^ ((p.1.val + p.2.val) / m) * u p.1 * v p.2).natDegree ≤ N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hr : (p.1.val + p.2.val) % m = r.val := hp.2
    have hconv := kummerWeight_conv_le (d := d) (m := m)
      (i := p.1.val) (j := p.2.val) (a := (u p.1).natDegree) (b := (v p.2).natDegree)
      hD le_rfl le_rfl
    rw [hr] at hconv
    have hle := hconv.trans (add_le_add (hu p.1) (hv p.2))
    have hdeg0 : r.val * d + m * (D ^ ((p.1.val + p.2.val) / m) * u p.1 * v p.2).natDegree
        ≤ t + s := hle
    have hdeg : m * (D ^ ((p.1.val + p.2.val) / m) * u p.1 * v p.2).natDegree
        ≤ t + s - r.val * d := by
      exact Nat.le_sub_of_add_le' hdeg0
    by_cases hm : m = 0
    · subst m
      exact absurd r.isLt (by omega)
    · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).mpr
      simpa [Nat.mul_comm] using hdeg
  have hsum : (mulMColumn m D u v r).natDegree ≤ N := by
    unfold mulMColumn
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ hterm
  unfold kummerWeight
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left m hsum) _) hN

/-- `mulM` 的每一列满足同样的权重预算。 -/
theorem kummerWeight_mulM_le {m d t s : ℕ} {D : F[X]} (hD : D.natDegree ≤ d)
    {u v : CFuncM m D}
    (hu : ∀ i : Fin m, kummerWeight d m i.val (u.A i) ≤ t)
    (hv : ∀ j : Fin m, kummerWeight d m j.val (v.A j) ≤ s) (r : Fin m) :
    kummerWeight d m r.val ((mulM m D u v).A r) ≤ t + s :=
  kummerWeight_mulMColumn_le hD u.A v.A hu hv r

end Kummer
end FormalDerivativeRiemann
