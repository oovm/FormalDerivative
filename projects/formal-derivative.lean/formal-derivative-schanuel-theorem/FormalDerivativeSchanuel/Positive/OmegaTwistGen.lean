import FormalDerivativeSchanuel.Positive.OmegaHalfGen

/-!
# 一般 `q` 的 Frobenius 扭转（25 号 · 卡点 (i)）

在 `KQ = F((u^{1/q}))` 上完成 `Ω` 的 Frobenius 扭转：

* 正向 Frobenius `frobK : k∞ →+* k∞`（`u ↦ u^q`，系数不动）及其系数公式；
* 有限层恒等式 `(1 − t·u^q)·frobK(Ω_N)(t) = Ω_{N+1}(t)`；
* 取系数极限得 `frobK(a_{k+1}) − u^q·frobK(a_k) = a_{k+1}`（`a_j = omegaCoeffG j`）；
* 由 `frobQ = embedQ ∘ frobK ∘ embedQ⁻¹` 得 `KQ` 中的系数扭转
  `frobInvQ(embedQ a_{k+1}) = embedQ a_{k+1} − embedQ u · embedQ a_k`。

这是 `q = 2` 版 `omegaCoeff_twist_coeff` 与 `frobInv_embedHalf_omegaCoeff` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 正向 Frobenius `u ↦ u^q` -/

/-- 指数乘以 `q`（加性）。 -/
def mulIntHom (F : Type*) [Fintype F] : ℤ →+ ℤ where
  toFun n := (Fintype.card F : ℤ) * n
  map_zero' := by simp
  map_add' x y := by ring

theorem mulIntHom_injective : Function.Injective (mulIntHom F) := by
  intro x y h
  simp only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := by positivity
  exact mul_left_cancel₀ (ne_of_gt hq) h

theorem mulIntHom_le_iff (g g' : ℤ) : mulIntHom F g ≤ mulIntHom F g' ↔ g ≤ g' := by
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := by positivity
  simp only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> nlinarith

/-- 指数嵌入 `ℤ ↪o ℤ`，`n ↦ q·n`。 -/
noncomputable def mulIntEmb (F : Type*) [Field F] [Fintype F] : ℤ ↪o ℤ :=
  OrderEmbedding.ofMapLEIff (mulIntHom F) (fun g g' => mulIntHom_le_iff F g g')

/-- **正向 Frobenius**：`u ↦ u^q`（系数在 `F_q` 中不动）。 -/
noncomputable def frobK : LaurentSeries F →+* LaurentSeries F where
  toFun := HahnSeries.embDomain (mulIntEmb F)
  map_one' := HahnSeries.embDomain_one _ (map_zero (mulIntHom F))
  map_mul' := HahnSeries.embDomain_mul _ (map_add (mulIntHom F))
  map_zero' := HahnSeries.embDomain_zero
  map_add' := HahnSeries.embDomain_add _

theorem frobK_apply (x : LaurentSeries F) :
    frobK F x = HahnSeries.embDomain (mulIntEmb F) x := rfl

/-- `frobK` 在像点处的系数。 -/
theorem frobK_coeff_apply (x : LaurentSeries F) (m : ℤ) :
    (frobK F x).coeff (mulIntHom F m) = x.coeff m := by
  rw [frobK_apply]
  exact HahnSeries.embDomain_coeff

/-- `frobK` 在非像点处系数为零。 -/
theorem frobK_coeff_eq_zero_of_notMem {x : LaurentSeries F} {n : ℤ}
    (hn : n ∉ Set.range (mulIntHom F)) : (frobK F x).coeff n = 0 := by
  rw [frobK_apply]
  exact HahnSeries.embDomain_of_notMem_range hn

/-- `frobK (u^n) = u^{q·n}`。 -/
theorem frobK_uG_pow (n : ℕ) :
    frobK F ((uG F) ^ n) = (uG F) ^ (Fintype.card F * n) := by
  rw [uG_pow F n]
  rw [show (frobK F (HahnSeries.single (n : ℤ) (1 : F)))
      = HahnSeries.single (mulIntHom F (n : ℤ)) (1 : F) by
    rw [frobK_apply]
    exact HahnSeries.embDomain_single]
  rw [uG_pow F (Fintype.card F * n)]
  congr 1

/-! ## 有限层恒等式 -/

/-- 递推：`Ω_{N+1} = Ω_N·(1 − t·u^{q^{N+1}})`。 -/
theorem omegaPolyG_succ (N : ℕ) :
    omegaPolyG F (N + 1)
      = omegaPolyG F N
        * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))
          * Polynomial.X) := by
  rw [omegaPolyG, Finset.prod_range_succ, ← omegaPolyG]

/-- **有限层扭转**：`(1 − t·u^q)·frobK(Ω_N)(t) = Ω_{N+1}(t)`。 -/
theorem one_sub_C_uG_pow_mul_map_frobK (N : ℕ) :
    (1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X)
      * (omegaPolyG F N).map (frobK F) = omegaPolyG F (N + 1) := by
  induction N with
  | zero =>
      have h : omegaPolyG F 0 = 1 := by rw [omegaPolyG, Finset.range_zero, Finset.prod_empty]
      have h1 : omegaPolyG F 1
          = 1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X := by
        rw [omegaPolyG, Finset.range_one, Finset.prod_singleton, pow_one]
      rw [h, h1, Polynomial.map_one, mul_one]
  | succ N ih =>
      rw [omegaPolyG_succ F (N + 1)]
      have hmap : (omegaPolyG F (N + 1)).map (frobK F)
          = (omegaPolyG F N).map (frobK F)
            * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 2))) * Polynomial.X) := by
        rw [omegaPolyG_succ F N, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          frobK_uG_pow F (Fintype.card F ^ (N + 1))]
        congr 2
        rw [show Fintype.card F * Fintype.card F ^ (N + 1) = Fintype.card F ^ (N + 2) from by
          rw [show N + 2 = (N + 1) + 1 from by omega, pow_succ]; ring]
      rw [hmap, ← mul_assoc, ih]

/-- **有限层系数扭转**（自然数次项）：
`frobK(a_{k+1,N}) − u^q·frobK(a_{k,N}) = a_{k+1,N+1}`。 -/
theorem coeff_twist_G (N k : ℕ) :
    frobK F ((omegaPolyG F N).coeff (k + 1))
        - (uG F) ^ Fintype.card F * frobK F ((omegaPolyG F N).coeff k)
      = (omegaPolyG F (N + 1)).coeff (k + 1) := by
  have h := one_sub_C_uG_pow_mul_map_frobK F N
  have h' : (1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X)
        * (omegaPolyG F N).map (frobK F)
      = (omegaPolyG F N).map (frobK F)
        - Polynomial.C ((uG F) ^ Fintype.card F)
          * (Polynomial.X * (omegaPolyG F N).map (frobK F)) := by ring
  rw [h'] at h
  have hc := congrArg (fun q : Polynomial (LaurentSeries F) => q.coeff (k + 1)) h
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_map, Polynomial.coeff_map] at hc
  exact hc

end OmegaGen
end Positive
end FormalDerivativeSchanuel
