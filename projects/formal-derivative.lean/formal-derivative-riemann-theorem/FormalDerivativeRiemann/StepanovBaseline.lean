import FormalDerivativeRiemann.FiberBridge

/-!
# 基准 Stepanov 点数界：`F = yB(x)`

对 `M(X)=X(X-1)(X-2)`、`B(X)=∏_{a∉{0,1,2}}(X-a)`，取 `F = y B(x)`。

本文件用有限纤维桥证明**仿射点界** `#C_aff(K) ≤ 2|K|-3`：

* 每个仿射 `C(K)` 点都是 `F` 的零点（根纤维由 `y=0`，其余由 `B(a)=0`）；
* 逐 `a` 用 `#Z_F(a) ≤ mult_a(N_F)`；
* 求和后用 `zero_budget` 与 `poleBudget(F)=2|K|-3`。

这条界与逐纤维计数相同，不声称 `Q+O(√Q)`。射影模型若只有一个无穷远点，
则射影点界为 `#C(K) ≤ 2|K|-2`（见 `projective_point_bound`）。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 5]

/-- `B(X) = ∏_{a∉{0,1,2}} (X-a)`。 -/
noncomputable def Bpoly : F[X] :=
  (Finset.univ \ roots2 (F := F)).prod (fun a => X - C a)

/-- 基准辅助函数 `F = y B(x)`。 -/
noncomputable def Fbase : CurveFun (F := F) :=
  ⟨0, Bpoly (F := F)⟩

/-- `B` 在非根点取零。 -/
theorem Bpoly_eval_zero_of_not_mem {a : F} (ha : a ∉ roots2 (F := F)) :
    (Bpoly (F := F)).eval a = 0 := by
  have ha' : a ∈ Finset.univ \ roots2 (F := F) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  have hfac : (X - C a : F[X]).eval a = 0 := by
    rw [eval_sub, eval_X, eval_C, sub_self]
  rw [Bpoly, eval_prod]
  exact Finset.prod_eq_zero ha' hfac

/-- `B` 非零。 -/
theorem Bpoly_ne_zero : (Bpoly (F := F)) ≠ 0 := by
  rw [Bpoly]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro a _
  exact X_sub_C_ne_zero (R := F) a

/-- `B` 的次数为 `|K|-3`。 -/
theorem natDegree_Bpoly : (Bpoly (F := F)).natDegree = Fintype.card F - 3 := by
  rw [Bpoly]
  rw [natDegree_prod_of_monic (s := Finset.univ \ roots2 (F := F))
    (f := fun a => (X - C a : F[X])) (fun a _ => monic_X_sub_C a)]
  have hcard : (Finset.univ \ roots2 (F := F)).card = Fintype.card F - 3 := by
    rw [Finset.card_sdiff]
    simp [roots2_card]
  simpa [natDegree_X_sub_C, hcard]

/-- `Fbase` 的范数非零。 -/
theorem Fbase_norm_ne_zero : (Fbase (F := F)).norm ≠ 0 := by
  have hM : (M2P (F := F)) ≠ 0 := (monic_M2P (F := F)).ne_zero
  have hB : (Bpoly (F := F)) ≠ 0 := Bpoly_ne_zero
  have h : (Fbase (F := F)).norm = -(M2P * Bpoly ^ 2) := by
    simp [Fbase, CurveFun.norm]
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero hM (pow_ne_zero 2 hB))

/-- `Fbase` 的极点预算为 `2|K|-3`。 -/
theorem poleBudget_Fbase : (Fbase (F := F)).poleBudget = 2 * Fintype.card F - 3 := by
  have hQ : 3 ≤ Fintype.card F := by
    calc 3 = (roots2 (F := F)).card := roots2_card.symm
      _ ≤ Fintype.card F := Finset.card_le_univ _
  unfold Fbase CurveFun.poleBudget
  simp [natDegree_Bpoly]
  omega

/-- 每个 `C(K)` 点都是 `Fbase` 的零点。 -/
theorem Fbase_evalAt_eq_zero {a b : F}
    (hb : b ^ 2 = (M2P (F := F)).eval a) :
    (Fbase (F := F)).evalAt a b = 0 := by
  unfold Fbase CurveFun.evalAt
  simp only [Polynomial.eval_zero, zero_add]
  by_cases ha : a ∈ roots2 (F := F)
  · have hM : (M2P (F := F)).eval a = 0 := by
      simp [roots2] at ha
      rcases ha with rfl | rfl | rfl <;> simp [M2P]
    have hb0 : b = 0 := by
      have h : b ^ 2 = 0 := by rw [hb, hM]
      have h' : b * b = 0 := by simpa [pow_two] using h
      exact mul_self_eq_zero.mp h'
    simp [hb0]
  · have hB : (Bpoly (F := F)).eval a = 0 := Bpoly_eval_zero_of_not_mem ha
    simp [hB]

/-- `Fbase` 的纤维就是曲线的完整纤维。 -/
theorem fiberZ_Fbase (a : F) :
    fiberZ (F := F) (Fbase (F := F)) a =
      Finset.univ.filter (fun b => b ^ 2 = (M2P (F := F)).eval a) := by
  ext b
  rw [mem_fiberZ, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, _⟩
    exact hb
  · intro hb
    exact ⟨hb, Fbase_evalAt_eq_zero hb⟩

/-- 仿射点类型。 -/
abbrev AffinePointP := {p : F × F // p.2 ^ 2 = (M2P (F := F)).eval p.1}

/-- 仿射点数等于各 `Fbase` 纤维点数之和。 -/
theorem affine_card_eq_sum_fiberZ :
    Fintype.card (AffinePointP (F := F)) =
      ∑ a : F, (fiberZ (F := F) (Fbase (F := F)) a).card := by
  let e : AffinePointP (F := F) ≃ Σ a : F, {b : F // b ^ 2 = (M2P (F := F)).eval a} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := by
        intro p
        rcases p with ⟨⟨a, b⟩, h⟩
        rfl
      right_inv := by
        intro s
        rcases s with ⟨a, b, h⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiberZ_Fbase]
  rw [Fintype.card_subtype]

/-- **基准 Stepanov 仿射点数界**：`#C_aff(K) ≤ 2|K|-3`。 -/
theorem baseline_point_bound :
    Fintype.card (AffinePointP (F := F)) ≤ 2 * Fintype.card F - 3 := by
  rw [affine_card_eq_sum_fiberZ]
  calc ∑ a : F, (fiberZ (F := F) (Fbase (F := F)) a).card
      ≤ ∑ a : F, (Fbase (F := F)).norm.rootMultiplicity a := by
        apply Finset.sum_le_sum
        intro a _
        exact fiberZ_card_le_rootMultiplicity (F := F) (Fbase (F := F)) a
          (Fbase_norm_ne_zero (F := F))
    _ ≤ (Fbase (F := F)).poleBudget := by
        simpa using zero_budget (F := F) (Fbase (F := F)) Finset.univ
    _ = 2 * Fintype.card F - 3 := poleBudget_Fbase

/-- 仿射点加唯一无穷远点的射影计数模型。 -/
abbrev ProjectivePointP := Option (AffinePointP (F := F))

/-- **射影点界**（仿射点 + 唯一无穷远点）：`#C(K) ≤ 2|K|-2`。 -/
theorem projective_point_bound :
    Fintype.card (ProjectivePointP (F := F)) ≤ 2 * Fintype.card F - 2 := by
  have hQ : 3 ≤ Fintype.card F := by
    calc 3 = (roots2 (F := F)).card := roots2_card.symm
      _ ≤ Fintype.card F := Finset.card_le_univ _
  have hcard : Fintype.card (ProjectivePointP (F := F)) =
      Fintype.card (AffinePointP (F := F)) + 1 := by
    simp [ProjectivePointP]
  rw [hcard]
  have h := baseline_point_bound (F := F)
  omega

end FormalDerivativeRiemann
