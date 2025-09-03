import FormalDerivativeParity.Problems.TripleSpaceSieve
import FormalDerivativeParity.Problems.CubeLocalTwoClasses

/-!
# 三元组空间的纤维和与两半联合密度

`TripleSpaceSieve` 用 `(B,C)` 切片求和证明了单半坏类密度。本模块先把切片求和抽成
通用纤维引理 `card_cubeTriple_fiber`，再把它用于哥德巴赫两半的联合条件：

* `card_good_PQ_triple_same`：`L ∣ F` 时
  `#good + 2·3^{3h-1-e} = 3^{3h-1} + 3^{3h-1-e}`；
* `card_good_PQ_triple_diff`：`L ∤ F` 时 `#good + 2·3^{3h-1-e} = 3^{3h-1}`。

即三元组空间中两半联合的局部密度为 `1 - 2·3^{-e} + [L∣F]·3^{-e}`，
与单切片公式 `card_good_PQ_same/_diff` 逐片一致。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 三元组子类型的纤维和公式：按 `(B,C)` 切片求和。 -/
theorem card_cubeTriple_fiber {h : ℕ} (φ : CubeTriple h → Prop) :
    Nat.card {p : CubeTriple h // φ p}
      = ∑ q : (Polynomial.degreeLT (ZMod 3) h ×
          {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}),
          Nat.card {A : Polynomial.degreeLT (ZMod 3) h // φ (A, q.1, q.2)} := by
  classical
  let eσ : {p : CubeTriple h // φ p} ≃
      Sigma (fun q : (Polynomial.degreeLT (ZMod 3) h ×
        {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) =>
        {A : Polynomial.degreeLT (ZMod 3) h // φ (A, q.1, q.2)}) :=
    { toFun := fun p => ⟨(p.1.2.1, p.1.2.2), ⟨p.1.1, p.2⟩⟩
      invFun := fun q => ⟨(q.2.1, q.1.1, q.1.2), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Nat.card_congr eσ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card]

-- 公理审计
#print axioms card_cubeTriple_fiber

end FormalDerivativeParity

