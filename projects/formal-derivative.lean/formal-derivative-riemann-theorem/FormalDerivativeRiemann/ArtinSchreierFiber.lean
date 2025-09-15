import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-!
# 特征二 Artin–Schreier 曲线：迹判据与纤维计数（逻辑块 F1-a/F1-b）

曲线族 `C_h : y² + y = x^{2^h+1}`（底域 `F₂`，`h ≥ 1`，亏格 `2^{h-1}`）。
本文件封装点数公式所需的两个独立输入：

* **迹判据**（`exists_sq_add_self_iff`）：在 `K = F_{2^n}` 上，
  `a` 能写成 `y² + y` 当且仅当 `Tr_{K/F₂} a = 0`。
  证明用有限维线性代数：`φ(y) = y² + y` 的核是 `F₂`（`span {1}`），
  故像的维数是 `n-1`；迹满射，核维数也是 `n-1`；包含 `im φ ⊆ ker Tr`
  由 `Tr(y²) = Tr(y)`（Frobenius 不变性）给出，维数相等故相等。
* **纤维计数**（`card_fiber_tr2`）：方程 `y² + y = a` 的解数
  为 `Tr a = 0` 时的 `2`，否则 `0`。

由此，`C_h` 在 `F_{2^n}` 上的仿射点数为
`Σ_x (1 + (-1)^{Tr(x^{2^h+1})})`，即 `#K + S_n`；
下一文件把 `S_n` 的平方根界归约到极化二次型的根空间。
-/

namespace FormalDerivativeRiemann
namespace ArtinSchreier

open Polynomial Finset
open scoped BigOperators

/-! ## 一般特征二域：Artin–Schreier 映射的核 -/

section GeneralCharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- 特征二恒等式 `y² + y = y(y+1)`。 -/
theorem sq_add_self_eq_mul (y : K) : y ^ 2 + y = y * (y + 1) := by ring

/-- 核刻画：`y² + y = 0 ↔ y = 0 ∨ y = 1`。 -/
theorem sq_add_self_eq_zero_iff {y : K} : y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1 := by
  rw [sq_add_self_eq_mul, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ?_
      have h' : y + 1 + 1 = 0 + 1 := by rw [h]
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h'
  · rintro (rfl | rfl)
    · simp
    · simpa using CharTwo.add_self_eq_zero (1 : K)

/-- `φ(y) = y² + y` 的加性。 -/
theorem sq_add_self_add (x y : K) : (x + y) ^ 2 + (x + y) = (x ^ 2 + x) + (y ^ 2 + y) := by
  have h2 : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    simpa using add_pow_char (p := 2) (x := x) (y := y)
  rw [h2]
  abel

end GeneralCharTwo

/-- 纤维基数：`{y : y² + y = a}` 可解时为 `2`，否则为 `0`。 -/
theorem card_fiber {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] (a : K) :
    (Finset.univ.filter (fun y : K => y ^ 2 + y = a)).card
      = if ∃ y : K, y ^ 2 + y = a then 2 else 0 := by
  classical
  by_cases hex : ∃ y : K, y ^ 2 + y = a
  · rw [if_pos hex]
    obtain ⟨y₀, hy₀⟩ := hex
    have hker : (Finset.univ.filter (fun y : K => y ^ 2 + y = 0)) = {(0 : K), 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact sq_add_self_eq_zero_iff
    have hbij : (Finset.univ.filter (fun y : K => y ^ 2 + y = a)).card
        = (Finset.univ.filter (fun y : K => y ^ 2 + y = 0)).card := by
      refine Finset.card_bij (fun y _ => y + y₀) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [sq_add_self_add, hy, hy₀, CharTwo.add_self_eq_zero]
      · intro y₁ _ y₂ _ h
        exact add_right_cancel h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨z + y₀, ?_, ?_⟩
        · rw [sq_add_self_add, hz, hy₀, zero_add]
        · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hbij, hker, Finset.card_pair (zero_ne_one)]
  · rw [if_neg hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact hex ⟨y, hy⟩

/-! ## `F_{2^n}` 上的迹 -/

section GaloisFieldTwo

variable {n : ℕ}

instance instFintypeGaloisFieldTwo (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _
instance instDecidableEqGaloisFieldTwo (n : ℕ) : DecidableEq (GaloisField 2 n) := Classical.decEq _

/-- `F_{2^n} → F₂` 的域迹。 -/
def tr2 (x : GaloisField 2 n) : ZMod 2 := Algebra.trace (ZMod 2) (GaloisField 2 n) x

/-- 迹作为线性映射。 -/
def tr2Lin : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) (GaloisField 2 n)

theorem tr2_def (x : GaloisField 2 n) :
    tr2 x = Algebra.trace (ZMod 2) (GaloisField 2 n) x := rfl

theorem tr2Lin_apply (x : GaloisField 2 n) : tr2Lin x = tr2 x := rfl

theorem tr2_add (x y : GaloisField 2 n) : tr2 (x + y) = tr2 x + tr2 y :=
  (tr2Lin).map_add x y

/-- 迹在 Frobenius `x ↦ x²` 下不变。 -/
theorem tr2_sq (x : GaloisField 2 n) : tr2 (x ^ 2) = tr2 x := by
  rw [tr2_def, tr2_def]
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 n)) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h
  simpa using h

/-- `Tr(y² + y) = 0`。 -/
theorem tr2_self_add (x : GaloisField 2 n) : tr2 (x ^ 2 + x) = 0 := by
  rw [tr2_add, tr2_sq]
  have : tr2 x + tr2 x = 0 := CharTwo.add_self_eq_zero _
  exact this

/-- 迹满射。 -/
theorem tr2_surjective : Function.Surjective (tr2 (n := n)) :=
  Algebra.trace_surjective (K := ZMod 2) (L := GaloisField 2 n)

/-- `φ(y) = y² + y` 视为 `F₂`-线性映射。 -/
def asLin : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n where
  toFun y := y ^ 2 + y
  map_add' x y := sq_add_self_add x y
  map_smul' c y := by
    have hc : c ^ 2 = c := by revert c; decide
    rw [Algebra.smul_def, Algebra.smul_def]
    calc (algebraMap (ZMod 2) (GaloisField 2 n) c * y) ^ 2
          + algebraMap (ZMod 2) (GaloisField 2 n) c * y
        = (algebraMap (ZMod 2) (GaloisField 2 n) c ^ 2 * y ^ 2)
          + algebraMap (ZMod 2) (GaloisField 2 n) c * y := by rw [mul_pow]
      _ = algebraMap (ZMod 2) (GaloisField 2 n) c * y ^ 2
          + algebraMap (ZMod 2) (GaloisField 2 n) c * y := by
          rw [← map_pow, hc]
      _ = algebraMap (ZMod 2) (GaloisField 2 n) c * (y ^ 2 + y) := by rw [mul_add]

/-- `asLin` 的取值公式。 -/
@[simp] theorem asLin_apply (y : GaloisField 2 n) : asLin y = y ^ 2 + y := rfl

/-- `asLin` 的核是 `F₂`（`span {1}`）。 -/
theorem ker_asLin :
    LinearMap.ker (asLin (n := n)) = Submodule.span (ZMod 2) {(1 : GaloisField 2 n)} := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hy
    rcases sq_add_self_eq_zero_iff.mp hy with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨c, rfl⟩
    rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
    · simp
    · rw [asLin_apply]
      simp only [one_smul, one_pow]
      exact CharTwo.add_self_eq_zero 1

/-- 像 = 迹的核：`y² + y` 的值域恰为零迹元素。 -/
theorem range_asLin_eq_ker_tr2 (hn : n ≠ 0) :
    LinearMap.range (asLin (n := n)) = LinearMap.ker (tr2Lin (n := n)) := by
  have hle : LinearMap.range (asLin (n := n)) ≤ LinearMap.ker (tr2Lin (n := n)) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, tr2Lin_apply]
    exact tr2_self_add y
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (asLin (n := n))
  have h2 := LinearMap.finrank_range_add_finrank_ker (tr2Lin (n := n))
  have hk : Module.finrank (ZMod 2) (LinearMap.ker (asLin (n := n))) = 1 := by
    rw [ker_asLin]
    exact finrank_span_singleton (K := ZMod 2) one_ne_zero
  have hr : Module.finrank (ZMod 2) (LinearMap.range (tr2Lin (n := n))) = 1 := by
    have htop : LinearMap.range (tr2Lin (n := n)) = ⊤ := by
      obtain ⟨x, hx⟩ := tr2_surjective (1 : ZMod 2)
      rw [Submodule.eq_top_iff']
      intro y
      rcases (show y = 0 ∨ y = 1 by revert y; decide) with rfl | rfl
      · exact Submodule.zero_mem _
      · exact ⟨x, by rw [tr2Lin_apply]; exact hx⟩
    rw [htop, finrank_top, Module.finrank_self]
  have hK : Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
    GaloisField.finrank (p := 2) (n := n) hn
  omega

/-- **迹判据**：`a` 可写成 `y² + y` 当且仅当 `Tr a = 0`。 -/
theorem exists_sq_add_self_iff (hn : n ≠ 0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y ^ 2 + y = a) ↔ tr2 a = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact tr2_self_add y
  · intro ha
    have hmem : a ∈ LinearMap.range (asLin (n := n)) := by
      rw [range_asLin_eq_ker_tr2 (n := n) hn, LinearMap.mem_ker, tr2Lin_apply]
      exact ha
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy⟩

/-- **纤维计数（迹形式）**：方程 `y² + y = a` 的解数为 `Tr a = 0` 时的 2，否则 0。 -/
theorem card_fiber_tr2 (hn : n ≠ 0) (a : GaloisField 2 n) :
    (Finset.univ.filter (fun y : GaloisField 2 n => y ^ 2 + y = a)).card
      = if tr2 a = 0 then 2 else 0 := by
  classical
  rw [card_fiber]
  by_cases h : tr2 a = 0
  · rw [if_pos (show ∃ y, y ^ 2 + y = a from (exists_sq_add_self_iff hn a).mpr h)]
    rw [if_pos h]
  · rw [if_neg (show ¬ ∃ y, y ^ 2 + y = a from
      fun hx => h ((exists_sq_add_self_iff hn a).mp hx))]
    rw [if_neg h]

end GaloisFieldTwo

end ArtinSchreier
end FormalDerivativeRiemann
