import FormalDerivativeRiemann.KummerCubicTwistSum
import Mathlib.Tactic.Group

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 立方类基础（逻辑块 S8b-5c2a）

* `omega_ne_zero`：`ω ≠ 0`；
* `omega_pairwise`：`1, u, u²`（`u = mk0 ω`）互异。

后续逻辑块将用它们建立"三扭曲集合互斥且覆盖 `Fˣ`"。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section CubeClasses

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- `ω ≠ 0`。 -/
theorem omega_ne_zero : ω ≠ 0 := by
  intro h
  have h3 := omega_cube hω
  rw [h] at h3
  simp at h3

/-- `1, u, u²`（`u = mk0 ω`）互异。 -/
theorem omega_pairwise :
    (1 : Fˣ) ≠ Units.mk0 ω (omega_ne_zero hω h3F) ∧
      (1 : Fˣ) ≠ (Units.mk0 ω (omega_ne_zero hω h3F)) ^ 2 ∧
      Units.mk0 ω (omega_ne_zero hω h3F)
        ≠ (Units.mk0 ω (omega_ne_zero hω h3F)) ^ 2 := by
  classical
  set u : Fˣ := Units.mk0 ω (omega_ne_zero hω h3F) with hu
  have hu1 : u ≠ 1 := by
    intro h
    apply omega_ne_one hω h3F
    have h1 : (u : F) = 1 := by rw [h]; rfl
    simpa [hu] using h1
  have hu2 : u ^ 2 ≠ 1 := by
    intro h
    apply omega_sq_ne_one hω h3F
    have hcast : ((u ^ 2 : Fˣ) : F) = ((1 : Fˣ) : F) := by rw [h]
    have hsq : (u : F) ^ 2 = 1 := by simpa using hcast
    simpa [hu] using hsq
  have hu12 : u ≠ u ^ 2 := by
    intro h
    have h2 : u * 1 = u * u := by
      calc u * 1 = u := mul_one u
        _ = u ^ 2 := h
        _ = u * u := by rw [pow_two]
    have h1 : (1 : Fˣ) = u := mul_left_cancel h2
    exact hu1 h1.symm
  exact ⟨hu1.symm, fun h => hu2 h.symm, hu12⟩

/-- 单位立方纤维至多 `3` 个元素（映入素域中 `X³ − x³` 的根集）。 -/
theorem fiber_cube_card_le (x : Fˣ) :
    (Finset.univ.filter (fun z : Fˣ => z ^ 3 = x ^ 3)).card ≤ 3 := by
  classical
  set S := Finset.univ.filter (fun z : Fˣ => z ^ 3 = x ^ 3) with hS
  have hcard : (S.image (fun z : Fˣ => (z : F))).card = S.card :=
    Finset.card_image_of_injective S (fun a b hab => Units.ext hab)
  rw [← hcard]
  have hsub : (S.image (fun z : Fˣ => (z : F)))
      ⊆ Finset.univ.filter
          (fun y : F => (X ^ 3 - C ((x : F) ^ 3) : F[X]).eval y = 0) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((z ^ 3 : Fˣ) : F) = ((x ^ 3 : Fˣ) : F) := by rw [hz.2]
    have hv : ((z : F)) ^ 3 = ((x : F)) ^ 3 := by simpa using hcast
    simp [hv]
  refine (Finset.card_le_card hsub).trans ?_
  have hdeg : (X ^ 3 - C ((x : F) ^ 3) : F[X]).natDegree ≤ 3 := by
    have h := Polynomial.natDegree_sub_le (X ^ 3 : F[X]) (C ((x : F) ^ 3))
    have h1 : (X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2 : (C ((x : F) ^ 3) : F[X]).natDegree = 0 := Polynomial.natDegree_C _
    omega
  have hne : (X ^ 3 - C ((x : F) ^ 3) : F[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : F[X] => p.coeff 3) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hcoeff
    simp at hcoeff
  exact (rootCount_le_natDegree _ hne).trans hdeg

/-- 非立方元的平方也非立方：`g = (g/u)³`。 -/
theorem not_cube_sq {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    ¬∃ u : Fˣ, u ^ 3 = g ^ 2 := by
  rintro ⟨u, hu⟩
  apply hg
  refine ⟨g * u⁻¹, ?_⟩
  calc (g * u⁻¹) ^ 3 = g ^ 3 * (u ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
    _ = g ^ 3 * (g ^ 2)⁻¹ := by rw [hu]
    _ = g := by
        rw [show g ^ 3 = g * g ^ 2 from by rw [pow_succ']]
        rw [mul_inv_cancel_right]

/-- 立方像的基数下界：`#F − 1 ≤ 3·|Cu|`。 -/
theorem card_le_three_mul_cubes :
    Fintype.card Fˣ ≤ 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
  classical
  have hsplit : (Finset.univ : Finset Fˣ).card
      = ∑ y ∈ Finset.univ.image (fun z : Fˣ => z ^ 3),
          (Finset.univ.filter (fun z : Fˣ => z ^ 3 = y)).card :=
    Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Fˣ))
      (f := fun z : Fˣ => z ^ 3)
      (t := Finset.univ.image (fun z : Fˣ => z ^ 3))
      (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [← Finset.card_univ (α := Fˣ), hsplit]
  calc ∑ y ∈ Finset.univ.image (fun z : Fˣ => z ^ 3),
        (Finset.univ.filter (fun z : Fˣ => z ^ 3 = y)).card
      ≤ ∑ y ∈ Finset.univ.image (fun z : Fˣ => z ^ 3), 3 := by
        refine Finset.sum_le_sum ?_
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact fiber_cube_card_le hω h3F x
    _ = 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- 三集合 `Cu`、`gCu`、`g²Cu` 的互斥（`g` 非立方）。 -/
theorem cubes_disjoint {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    Disjoint (Finset.univ.image (fun z : Fˣ => z ^ 3))
        (Finset.univ.image (fun z : Fˣ => g * z ^ 3)) ∧
      Disjoint (Finset.univ.image (fun z : Fˣ => z ^ 3))
        (Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)) ∧
      Disjoint (Finset.univ.image (fun z : Fˣ => g * z ^ 3))
        (Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)) := by
  classical
  have hcube_ratio : ∀ a b : Fˣ,
      a ^ 3 = g * b ^ 3 → ∃ u : Fˣ, u ^ 3 = g := by
    intro a b hab
    refine ⟨a * b⁻¹, ?_⟩
    calc (a * b⁻¹) ^ 3 = a ^ 3 * (b ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g * b ^ 3) * (b ^ 3)⁻¹ := by rw [hab]
      _ = g := mul_inv_cancel_right _ _
  have hcube_ratio2 : ∀ a b : Fˣ,
      a ^ 3 = g ^ 2 * b ^ 3 → ∃ u : Fˣ, u ^ 3 = g ^ 2 := by
    intro a b hab
    refine ⟨a * b⁻¹, ?_⟩
    calc (a * b⁻¹) ^ 3 = a ^ 3 * (b ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g ^ 2 * b ^ 3) * (b ^ 3)⁻¹ := by rw [hab]
      _ = g ^ 2 := mul_inv_cancel_right _ _
  constructor
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_image] at hy1 hy2
    obtain ⟨a, _, ha⟩ := hy1
    obtain ⟨b, _, hb⟩ := hy2
    exact hg (hcube_ratio a b (by rw [ha, hb]))
  constructor
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_image] at hy1 hy2
    obtain ⟨a, _, ha⟩ := hy1
    obtain ⟨b, _, hb⟩ := hy2
    exact not_cube_sq hω h3F hg (hcube_ratio2 a b (by rw [ha, hb]))
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_image] at hy1 hy2
    obtain ⟨a, _, ha⟩ := hy1
    obtain ⟨b, _, hb⟩ := hy2
    apply hg
    refine ⟨a * b⁻¹, ?_⟩
    have hga : g * a ^ 3 = g ^ 2 * b ^ 3 := by rw [ha, hb]
    have hg2 : g ^ 2 * b ^ 3 = g * (g * b ^ 3) := by rw [sq, mul_assoc]
    rw [hg2] at hga
    have h1 : a ^ 3 = g * b ^ 3 := mul_left_cancel hga
    calc (a * b⁻¹) ^ 3 = a ^ 3 * (b ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g * b ^ 3) * (b ^ 3)⁻¹ := by rw [h1]
      _ = g := mul_inv_cancel_right _ _

/-- 三集合基数相等（平移双射）。 -/
theorem cubesMul_card (g : Fˣ) :
    (Finset.univ.image (fun z : Fˣ => g * z ^ 3)).card
      = (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
  classical
  have himg : (Finset.univ.image (fun z : Fˣ => g * z ^ 3))
      = (Finset.univ.image (fun z : Fˣ => z ^ 3)).image (fun y : Fˣ => g * y) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z ^ 3, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  rw [himg]
  exact Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h)

/-- **覆盖**：`g` 非立方时 `Fˣ = Cu ∪ gCu ∪ g²Cu`。 -/
theorem cubes_cover {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    (Finset.univ : Finset Fˣ)
      = Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3) := by
  classical
  obtain ⟨hd1, hd2, hd3⟩ := cubes_disjoint hω h3F hg
  have hcard3 : (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)).card
      = 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
    have hout : Disjoint (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3))
        (Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)) :=
      disjoint_union_left.mpr ⟨hd2, hd3⟩
    rw [Finset.card_union_of_disjoint hout]
    rw [Finset.card_union_of_disjoint hd1]
    rw [cubesMul_card hω h3F g, cubesMul_card hω h3F (g ^ 2)]
    ring
  have hge : Fintype.card Fˣ
      ≤ (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)).card := by
    rw [hcard3]
    exact card_le_three_mul_cubes hω h3F
  have hle : (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)).card ≤ Fintype.card Fˣ := by
    rw [← Finset.card_univ (α := Fˣ)]
    exact Finset.card_le_card (Finset.subset_univ _)
  have heq : (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)).card = Fintype.card Fˣ := by
    omega
  have hunion : (Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ heq
  exact hunion.symm

/-- **三分类**：`g` 非立方 ⇒ 每个 `d ≠ 0` 的 `d, gd, g²d` 中至少有一个立方。 -/
theorem cube_trichotomy {g d : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    (∃ u, u ^ 3 = d) ∨ (∃ u, u ^ 3 = g * d) ∨ (∃ u, u ^ 3 = g ^ 2 * d) := by
  classical
  have hcover := cubes_cover hω h3F hg
  have hd : d ∈ Finset.univ.image (fun z : Fˣ => z ^ 3)
      ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
      ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3) := by
    rw [← hcover]
    exact Finset.mem_univ d
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · rcases Finset.mem_union.mp hd1 with h | h
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨u, hu⟩
    · -- d = g·u³ ⇒ g²d = (gu)³
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
      right; right
      refine ⟨g * u, ?_⟩
      calc (g * u) ^ 3 = g ^ 3 * u ^ 3 := by rw [mul_pow]
        _ = g ^ 2 * (g * u ^ 3) := by group
        _ = g ^ 2 * d := by rw [hu]
  · -- d = g²u³ ⇒ gd = (gu)³
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hd2
    right; left
    refine ⟨g * u, ?_⟩
    calc (g * u) ^ 3 = g ^ 3 * u ^ 3 := by rw [mul_pow]
      _ = g * (g ^ 2 * u ^ 3) := by group
      _ = g * d := by rw [hu]

/-- **互斥**：三分类中至多一个成立。 -/
theorem cube_trichotomy_excl {g d : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    ¬((∃ u, u ^ 3 = d) ∧ (∃ u, u ^ 3 = g * d)) ∧
      ¬((∃ u, u ^ 3 = d) ∧ (∃ u, u ^ 3 = g ^ 2 * d)) ∧
      ¬((∃ u, u ^ 3 = g * d) ∧ (∃ u, u ^ 3 = g ^ 2 * d)) := by
  classical
  have hratio : ∀ a b : Fˣ, a ^ 3 = d → b ^ 3 = g * d →
      ∃ u : Fˣ, u ^ 3 = g := by
    intro a b ha hb
    refine ⟨b * a⁻¹, ?_⟩
    calc (b * a⁻¹) ^ 3 = b ^ 3 * (a ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g * d) * (d)⁻¹ := by rw [ha, hb]
      _ = g := by
          group
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hg (hratio a b ha hb)
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply not_cube_sq hω h3F hg
    refine ⟨b * a⁻¹, ?_⟩
    calc (b * a⁻¹) ^ 3 = b ^ 3 * (a ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g ^ 2 * d) * (d)⁻¹ := by rw [ha, hb]
      _ = g ^ 2 := by
          group
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply hg
    refine ⟨b * a⁻¹, ?_⟩
    calc (b * a⁻¹) ^ 3 = b ^ 3 * (a ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (g ^ 2 * d) * (g * d)⁻¹ := by rw [ha, hb]
      _ = g := by
          rw [mul_inv_rev]
          group
          
end CubeClasses

end FormalDerivativeRiemann
