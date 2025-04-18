import FormalDerivativeParity.Problems.TripleSpaceCard
import FormalDerivativeParity.Problems.CubeSieveExact

/-!
# 三元组空间里的坏类密度

`TripleSpaceCard` 给出样本空间大小 `3^(3h-1)`。本模块证明：固定不可约模 `L`（`deg L = e ≤ h`），
三元组中满足 `L ∣ A³ + XB³ + X²C³` 的恰有 `3^(3h-1-e)` 个（`card_bad_cubeTriple`），
即坏类在样本空间中的密度恰为 `3^{-e}`。

证明：把三元组按 `(B,C)` 切片，`A ↦ A³` 的切片解数由 `card_bad_cube_eq` 给出 `3^(h-e)`；
再用 sigma 型等价把三元组子类型写成切片上的纤维和，逐片求和。
这是“局部因子 = 样本空间密度”在三元组模型中的精确陈述。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 三元组空间中的坏类基数：密度恰为 `3^(-e)`。 -/
theorem card_bad_cubeTriple {L : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L)
    {e h : ℕ} (he : L.natDegree = e) (hh : 1 ≤ h) (heh : e ≤ h) :
    Nat.card {p : CubeTriple h // L ∣ cubeTriplePoly p} = 3 ^ (3 * h - 1 - e) := by
  classical
  -- 切片常数：`c(B,C) = -(XB³ + X²C³)`
  let cfun : (Polynomial.degreeLT (ZMod 3) h ×
      {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) → (ZMod 3)[X] :=
    fun q => -(X * (q.1 : (ZMod 3)[X]) ^ 3 + X ^ 2 * (q.2.1 : (ZMod 3)[X]) ^ 3)
  -- 三元组子类型 ≃ `(B,C)` 切片上的纤维和
  let eσ : {p : CubeTriple h // L ∣ cubeTriplePoly p} ≃
      Sigma (fun q : (Polynomial.degreeLT (ZMod 3) h ×
        {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) =>
        {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - cfun q}) :=
    { toFun := fun p =>
        ⟨(p.1.2.1, p.1.2.2), ⟨p.1.1, by
          have hc : (p.1.1 : (ZMod 3)[X]) ^ 3 - cfun (p.1.2.1, p.1.2.2) =
              cubeTriplePoly p.1 := by
            show (p.1.1 : (ZMod 3)[X]) ^ 3 - -(X * (p.1.2.1 : (ZMod 3)[X]) ^ 3 +
              X ^ 2 * (p.1.2.2.1 : (ZMod 3)[X]) ^ 3) =
              (p.1.1 : (ZMod 3)[X]) ^ 3 + X * (p.1.2.1 : (ZMod 3)[X]) ^ 3 +
                X ^ 2 * (p.1.2.2.1 : (ZMod 3)[X]) ^ 3
            ring
          rw [hc]
          exact p.2⟩⟩
      invFun := fun q =>
        ⟨(q.2.1, q.1.1, q.1.2), by
          have hc : cubeTriplePoly (q.2.1, q.1.1, q.1.2) =
              (q.2.1 : (ZMod 3)[X]) ^ 3 - cfun q.1 := by
            show (q.2.1 : (ZMod 3)[X]) ^ 3 + X * (q.1.1 : (ZMod 3)[X]) ^ 3 +
                X ^ 2 * (q.1.2.1 : (ZMod 3)[X]) ^ 3 =
              (q.2.1 : (ZMod 3)[X]) ^ 3 - -(X * (q.1.1 : (ZMod 3)[X]) ^ 3 +
                X ^ 2 * (q.1.2.1 : (ZMod 3)[X]) ^ 3)
            ring
          rw [hc]
          exact q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  have hcard : Nat.card {p : CubeTriple h // L ∣ cubeTriplePoly p}
      = ∑ q : (Polynomial.degreeLT (ZMod 3) h ×
          {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}),
          Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
            L ∣ (A : (ZMod 3)[X]) ^ 3 - cfun q} := by
    rw [Nat.card_congr eσ, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card]
  calc Nat.card {p : CubeTriple h // L ∣ cubeTriplePoly p}
      = ∑ q : (Polynomial.degreeLT (ZMod 3) h ×
          {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}),
          Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
            L ∣ (A : (ZMod 3)[X]) ^ 3 - cfun q} := hcard
    _ = ∑ _q : (Polynomial.degreeLT (ZMod 3) h ×
          {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}), 3 ^ (h - e) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        exact card_bad_cube_eq hL hirr he heh
    _ = Fintype.card (Polynomial.degreeLT (ZMod 3) h ×
          {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) * 3 ^ (h - e) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ = (3 ^ h * 3 ^ (h - 1)) * 3 ^ (h - e) := by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          card_degreeLT_nat, card_monicDeg_nat]
    _ = 3 ^ (3 * h - 1 - e) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

-- 公理审计
#print axioms card_bad_cubeTriple

end FormalDerivativeParity
