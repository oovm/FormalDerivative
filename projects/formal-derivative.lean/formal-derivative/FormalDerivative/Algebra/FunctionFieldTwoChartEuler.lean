import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Order.Interval.Set.Card

/-!
# 两图 Euler 特征：对角 Laurent 单项式模型

本文件只交付坐标公式中可独立验证的对角模型：对整数移位 `a i`，直接计算
Laurent 系数格子的 `H0`、`H1` 维数及 Euler 特征 `r - ∑ a i`。

这里的 `Y` 是无穷图坐标，`Y=0` 对应无穷远点。目标 `S` 只应计入该点的
过渡矩阵极点指数，**不是**完整的 `deg 𝔇∞`：后者还包含 `Y ≠ 0` 以及与
有限图重复的位置，不能不加过滤地计入 Riemann–Roch。

本文件没有定义一般的 `twoChartSmithSum`，没有证明行列式在左右基变换下的
局部赋值不变性，也没有证明一般过渡矩阵等价于上述对角单项式模型。
这里的 `H0/H1` 同样没有接回 `FunctionFieldTwoChartH1.lean` 中的
`twoChartH0/twoChartH1`。因此，一般函数域的
`twoChartChi = r - twoChartSmithSum` 仍是缺口。
-/

namespace FormalDerivative

open scoped Polynomial
open Module Polynomial Matrix

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace TwoChartMonomial

variable (F : Type*) [Field F]

/-- 单个 Laurent 系数。指数 `n : ℤ` 对应 `Y^n`。 -/
abbrev Coeff := ℤ →₀ F

/-- `Y`-多项式格子的指数条件：`0 ≤ n`。 -/
def polynomialLattice : Submodule F (Coeff F) :=
  Finsupp.supported F F (Set.Ici (0 : ℤ))

/-- 乘以 `Y^a` 后，`F[Y]` 的像为指数 `a ≤ n` 的格子。 -/
def shiftedPolynomialLattice (a : ℤ) : Submodule F (Coeff F) :=
  Finsupp.supported F F (Set.Ici a)

/-- 有限图多项式格子的局部模型：`n ≤ -a`。 -/
def finiteLattice (a : ℤ) : Submodule F (Coeff F) :=
  Finsupp.supported F F (Set.Iic (-a))

/-- 两图之和的局部模型：`n ≤ -a` 或 `0 ≤ n`。 -/
def sumLattice (a : ℤ) : Submodule F (Coeff F) :=
  finiteLattice F a ⊔ polynomialLattice F

theorem polynomialLattice_eq_supported :
    polynomialLattice F = Finsupp.supported F F (Set.Ici (0 : ℤ)) := rfl

theorem finiteLattice_eq_supported (a : ℤ) :
    finiteLattice F a = Finsupp.supported F F (Set.Iic (-a)) := rfl

theorem mem_polynomialLattice {f : Coeff F} :
    f ∈ polynomialLattice F ↔ ∀ n < (0 : ℤ), f n = 0 := by
  rw [polynomialLattice, Finsupp.mem_supported']
  constructor
  · intro h n hn
    exact h n (not_le.mpr hn)
  · intro h n hn
    exact h n (not_le.mp hn)

theorem mem_finiteLattice (a : ℤ) {f : Coeff F} :
    f ∈ finiteLattice F a ↔ ∀ n > -a, f n = 0 := by
  rw [finiteLattice, Finsupp.mem_supported']
  constructor
  · intro h n hn
    exact h n (not_le.mpr hn)
  · intro h n hn
    exact h n (not_le.mp hn)

/-- `H0` 的指数支撑为 `0 ≤ n ≤ -a`。 -/
def h0 (a : ℤ) : Submodule F (Coeff F) :=
  Finsupp.supported F F (Set.Icc (0 : ℤ) (-a))

theorem h0_eq_inf (a : ℤ) :
    h0 F a = finiteLattice F a ⊓ polynomialLattice F := by
  rw [h0, finiteLattice, polynomialLattice, ← Finsupp.supported_inter]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
  constructor
  · exact fun h => ⟨h.2, h.1⟩
  · exact fun h => ⟨h.2, h.1⟩

/-- 区间 `Icc 0 (-a)` 上的有限支撑函数与该区间上的函数线性等价。 -/
def h0EquivFin (a : ℤ) :
    h0 F a ≃ₗ[F] (Set.Icc (0 : ℤ) (-a) → F) := by
  classical
  letI : Fintype (Set.Icc (0 : ℤ) (-a)) := Set.finite_Icc _ _ |>.fintype
  exact (Finsupp.supportedEquivFinsupp (R := F) (Set.Icc (0 : ℤ) (-a))).trans
    (Finsupp.linearEquivFunOnFinite F F (Set.Icc (0 : ℤ) (-a)))

theorem finrank_h0 (a : ℤ) :
    Module.finrank F (h0 F a) = (1 - a).toNat := by
  classical
  rw [(h0EquivFin F a).finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Module.finrank_self,
    Nat.smul_one_eq_cast]
  rw [Set.fintypeCard_eq_ncard, Set.ncard_Icc, Int.card_Icc]
  congr 2 <;> omega

/-- `H1` 的缺失指数区间为 `-a < n < 0`。 -/
def h1Indices (a : ℤ) : Set ℤ := Set.Ioo (-a) 0

/-- 商 `B01/(B0+B∞)` 的单项式模型。 -/
abbrev H1 (a : ℤ) : Type _ :=
  Coeff F ⧸ sumLattice F a

/-- 从 Laurent 全体系数到缺失区间上的函数的限制映射。 -/
abbrev h1Target (a : ℤ) : Type _ := h1Indices a → F

instance (a : ℤ) : AddCommGroup (h1Target F a) := by
  exact Pi.addCommGroup

instance (a : ℤ) : Module F (h1Target F a) := by
  exact Pi.module _ _ _

/-- 只保留 `-a < n < 0` 的系数。 -/
def missingPart (a : ℤ) : Coeff F →ₗ[F] h1Target F a where
  toFun f n := f n.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem missingPart_surjective (a : ℤ) : Function.Surjective (missingPart F a) := by
  classical
  letI : Fintype (h1Indices a) := Set.finite_Ioo _ _ |>.fintype
  intro f
  let f' : h1Indices a →₀ F :=
    (Finsupp.linearEquivFunOnFinite F F (h1Indices a)).symm f
  refine ⟨Finsupp.mapDomain Subtype.val f', ?_⟩
  funext n
  change (Finsupp.mapDomain Subtype.val f') n.1 = f n
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective f' n]
  exact congrFun
    (LinearEquiv.apply_symm_apply
      (Finsupp.linearEquivFunOnFinite F F (h1Indices a)) f) n

theorem ker_missingPart_eq_sum (a : ℤ) :
    LinearMap.ker (missingPart F a) = sumLattice F a := by
  classical
  ext f
  constructor
  · intro hf
    have hf0 : missingPart F a f = 0 := LinearMap.mem_ker.mp hf
    have hzero : ∀ n ∈ Set.Ioo (-a) 0, f n = 0 := by
      intro n hn
      exact congrFun hf0 ⟨n, hn⟩
    rw [show f = f.filter (fun n => n ≤ -a) + f.filter (fun n => ¬n ≤ -a) by
      ext n
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
      by_cases hleft : n ≤ -a <;> simp [hleft]]
    refine Submodule.add_mem_sup ?_ ?_
    · exact (Finsupp.mem_supported' F (f.filter (fun n => n ≤ -a))).2 fun n hn =>
        Finsupp.filter_apply_neg _ _ hn
    · exact (Finsupp.mem_supported' F (f.filter (fun n => ¬n ≤ -a))).2 fun n hn => by
        have hnneg : n < 0 := not_le.mp hn
        by_cases hleft : n ≤ -a
        · exact Finsupp.filter_apply_neg _ _ (not_not.mpr hleft)
        · have hmid : n ∈ Set.Ioo (-a) 0 := ⟨not_le.mp hleft, hnneg⟩
          rw [Finsupp.filter_apply, ite_eq_left hleft, hzero n hmid]
  · intro hf
    change f ∈ finiteLattice F a ⊔ polynomialLattice F at hf
    rw [Submodule.mem_sup] at hf
    obtain ⟨u, hu, v, hv, rfl⟩ := hf
    apply LinearMap.mem_ker.mpr
    funext n
    have hnleft : ¬n.1 ≤ -a := not_le.mpr n.2.1
    have hnright : ¬(0 : ℤ) ≤ n.1 := not_le.mpr n.2.2
    have hu0 : u n.1 = 0 := (Finsupp.mem_supported' F u).1 hu n.1 hnleft
    have hv0 : v n.1 = 0 := (Finsupp.mem_supported' F v).1 hv n.1 hnright
    change (u + v) n.1 = 0
    rw [Finsupp.coe_add, Pi.add_apply, hu0, hv0, add_zero]

/-- `H1` 与缺失指数区间上的函数空间线性等价。 -/
def h1Equiv (a : ℤ) : H1 F a ≃ₗ[F] h1Target F a := by
  let e := (missingPart F a).quotKerEquivOfSurjective (missingPart_surjective F a)
  exact (Submodule.quotEquivOfEq _ _ (ker_missingPart_eq_sum F a).symm).trans e

theorem finrank_h1 (a : ℤ) :
    Module.finrank F (H1 F a) = (a - 1).toNat := by
  classical
  letI : Fintype (h1Indices a) := Set.finite_Ioo _ _ |>.fintype
  rw [(h1Equiv F a).finrank_eq]
  change Module.finrank F (h1Indices a → F) = _
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Module.finrank_self,
    Nat.smul_one_eq_cast]
  rw [Set.fintypeCard_eq_ncard, h1Indices, Set.ncard_Ioo, Int.card_Ioo]
  congr 2 <;> omega

/-- 单个对角分量的整数 Euler 特征 `1-a`。 -/
theorem chi (a : ℤ) :
    (Module.finrank F (h0 F a) : ℤ) - (Module.finrank F (H1 F a) : ℤ) = 1 - a := by
  rw [finrank_h0, finrank_h1]
  have h := Int.toNat_sub_toNat_neg (1 - a)
  have hneg : -(1 - a) = a - 1 := by omega
  rw [hneg] at h
  exact h

/-- 非负极点指数时，`a` 就是该分量的极点和。 -/
theorem chi_of_nonneg (a : ℤ) (_ha : 0 ≤ a) :
    (Module.finrank F (h0 F a) : ℤ) - (Module.finrank F (H1 F a) : ℤ) = 1 - a :=
  chi F a

/-- 每个 H0 分量都有限维。 -/
instance h0ModuleFinite (a : ℤ) : Module.Finite F (h0 F a) := by
  classical
  letI : Fintype (Set.Icc (0 : ℤ) (-a)) := Set.finite_Icc _ _ |>.fintype
  have hfin : Module.Finite F (Set.Icc (0 : ℤ) (-a) → F) := inferInstance
  exact Module.Finite.equiv (h0EquivFin F a).symm

/-- 每个 H1 分量都有限维。 -/
instance h1ModuleFinite (a : ℤ) : Module.Finite F (H1 F a) := by
  classical
  letI : Fintype (h1Indices a) := Set.finite_Ioo _ _ |>.fintype
  have hfin : Module.Finite F (h1Target F a) := inferInstance
  exact Module.Finite.equiv (h1Equiv F a).symm

/-- `r` 个对角分量的 H0。 -/
abbrev DiagH0 {r : ℕ} (a : Fin r → ℤ) : Type _ :=
  ∀ i, h0 F (a i)

/-- `r` 个对角分量的 H1，环境取逐分量 Laurent 系数。 -/
abbrev DiagH1 {r : ℕ} (a : Fin r → ℤ) : Type _ :=
  (∀ _i : Fin r, Coeff F) ⧸
    Submodule.pi Set.univ (fun i => sumLattice F (a i))

theorem finrank_diagH0 {r : ℕ} (a : Fin r → ℤ) :
    Module.finrank F (DiagH0 F a) = ∑ i, (1 - a i).toNat := by
  classical
  haveI hfree : ∀ i, Module.Free F (h0 F (a i)) := fun i =>
    Module.Free.of_divisionRing F (h0 F (a i))
  rw [Module.finrank_pi_fintype]
  simp_rw [finrank_h0]

theorem finrank_diagH1 {r : ℕ} (a : Fin r → ℤ) :
    Module.finrank F (DiagH1 F a) = ∑ i, (a i - 1).toNat := by
  classical
  haveI hfree : ∀ i, Module.Free F (H1 F (a i)) := fun i =>
    Module.Free.of_divisionRing F (H1 F (a i))
  rw [(Submodule.quotientPi (fun i => sumLattice F (a i))).finrank_eq,
    Module.finrank_pi_fintype]
  simp_rw [finrank_h1]

/-- **对角 Laurent 模型的 Euler 公式**：`χ = r - ∑ a_i`。 -/
theorem diagonal_chi {r : ℕ} (a : Fin r → ℤ) :
    (Module.finrank F (DiagH0 F a) : ℤ) -
      (Module.finrank F (DiagH1 F a) : ℤ) = r - ∑ i, a i := by
  rw [finrank_diagH0, finrank_diagH1]
  push_cast
  have hterm : ∀ i : Fin r,
      ((1 - a i).toNat : ℤ) - ((a i - 1).toNat : ℤ) = 1 - a i := by
    intro i
    have h := Int.toNat_sub_toNat_neg (1 - a i)
    have hneg : -(1 - a i) = a i - 1 := by omega
    rw [hneg] at h
    exact h
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hterm i)]
  simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]

end TwoChartMonomial

end

end FormalDerivative
