import FormalDerivativeSchanuel.FieldTrdeg
import FormalDerivativeSchanuel.Positive.CarlitzSchanuelG

/-!
# 任意系数域上的 Carlitz 型 Schanuel 命题形状

现有求值实现位于 `k∞ = F((u))`，而完整 `C∞` 还包含代数元及其极限。
本文件把不依赖具体求值实现的部分提升到任意域扩张 `C/k`，并固定完整点值命题的量词。
实际 `e_C : C → C` 的构造与 `C∞` 的具体表示由后续桥接层提供。
-/

namespace FormalDerivativeSchanuel
namespace Positive

open Cardinal

universe u

/-- **任意值域上的 Carlitz–Schanuel 不等式**：给定基域 `k`、值域 `C` 和指数映射 `e`，
`k`-线性无关的 `z_i` 应使 `k(z_i,e(z_i))` 的 trdeg 至少为 `n`。

这里不对 `e(z_i)` 加代数性限制，也不把 `C` 缩成 `k∞`。 -/
def CarlitzSchanuelOver {K C : Type u} [Field K] [Field C] [Algebra K C]
    (e : C → C) : Prop :=
  ∀ (n : ℕ) (z : Fin n → C),
    LinearIndependent K z →
    (n : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range z ∪ Set.range (fun i => e (z i))))

/-- 若 `z_i` 已代数独立，则任意值域上的目标不等式立即成立。 -/
theorem carlitzSchanuelOver_of_algebraicIndependent
    {K C : Type u} [Field K] [Field C] [Algebra K C] (e : C → C)
    {n : ℕ} {z : Fin n → C} (h : AlgebraicIndependent K z) :
    (n : Cardinal) ≤ Algebra.trdeg K
      ↥(IntermediateField.adjoin K (Set.range z ∪ Set.range (fun i => e (z i)))) :=
  le_trdeg_adjoin_of_subset (S := Set.range z) (T := Set.range z ∪ Set.range (e ∘ z))
    (fun _ hx => Or.inl hx) (fin_card_le_trdeg_adjoin_range h)

namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- 现有 `LaurentSeries F` 上的目标是一般 `CarlitzSchanuelOver` 的特例。 -/
theorem carlitzSchanuelG_iff_over :
    CarlitzSchanuelG F ↔ CarlitzSchanuelOver (K := KAdjoinG F) (expCarlitzEvalG F) := by
  rfl

end OmegaGen

end Positive
end FormalDerivativeSchanuel
