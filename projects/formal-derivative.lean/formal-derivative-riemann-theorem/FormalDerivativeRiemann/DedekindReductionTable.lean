import FormalDerivativeRiemann.DedekindReductionCRT

/-!
# 固定整基的乘法表方程

同一张整数表适用于所有模数，不要求整数环由单一元素生成。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K ι : Type*} [Field K] [Fintype ι] (b : Basis ι ℤ (𝓞 K)) (m : ℕ)

def TableSolution (v : ι → ZMod m) : Prop :=
  b.constr ℤ v 1 = 1 ∧ ∀ i j, b.constr ℤ v (b i * b j) = v i * v j

theorem tableSolution_iff (v : ι → ZMod m) :
    TableSolution b m v ↔
      (∑ k, b.repr 1 k • v k) = 1 ∧
      ∀ i j, (∑ k, b.repr (b i * b j) k • v k) = v i * v j := by
  simp only [TableSolution, Basis.constr_apply_fintype]
  rfl

theorem tableSolution_mul {v : ι → ZMod m} (hv : TableSolution b m v) (x y : 𝓞 K) :
    b.constr ℤ v (x*y) = b.constr ℤ v x * b.constr ℤ v y := by
  have h (i : ι) : b.constr ℤ v (b i*y) = v i * b.constr ℤ v y := by
    conv_lhs => rw [← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hv.2, Basis.constr_basis]
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, h, Basis.constr_basis]

noncomputable def tableToReduction (v : {v : ι → ZMod m // TableSolution b m v}) :
    𝓞 K →+* ZMod m where
  toFun := b.constr ℤ v.val
  map_one' := v.property.1
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := tableSolution_mul b m v.property

omit [Fintype ι] in
theorem reduction_basis_eval (f : 𝓞 K →+* ZMod m) (x : 𝓞 K) :
    b.constr ℤ (fun i => f (b i)) x = f x := by
  have h : b.constr ℤ (fun i => f (b i)) = f.toAddMonoidHom.toIntLinearMap := by
    apply b.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  rw [h]
  rfl

noncomputable def reductionTableEquiv :
    (𝓞 K →+* ZMod m) ≃ {v : ι → ZMod m // TableSolution b m v} where
  toFun f := ⟨fun i => f (b i), by
    refine ⟨?_, fun i j => ?_⟩
    · rw [reduction_basis_eval, map_one]
    · rw [reduction_basis_eval, map_mul]⟩
  invFun := tableToReduction b m
  left_inv f := by
    ext x
    exact reduction_basis_eval b m f x
  right_inv v := by
    apply Subtype.ext
    funext i
    exact b.constr_basis ℤ v.val i

theorem reductionCount_table :
    reductionCount K m = Nat.card {v : ι → ZMod m // TableSolution b m v} :=
  Nat.card_congr (reductionTableEquiv b m)

theorem linearMultiplicity_table [NumberField K] {p : ℕ} (hp : p.Prime) :
    linearMultiplicity K p = Nat.card {v : ι → ZMod p // TableSolution b p v} :=
  (linearMultiplicity_eq_reductions K hp).trans (reductionCount_table b p)

end FormalDerivativeRiemann.Dedekind
