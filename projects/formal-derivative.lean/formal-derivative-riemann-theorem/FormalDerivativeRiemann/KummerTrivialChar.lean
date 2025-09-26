import FormalDerivativeRiemann.KummerPointCount

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 点数分解的平凡项消去（逻辑块 G4b）

G4 给出 `N_aff(D) = Z(D) + Σ_{φ ∈ X_m} S(φ, D)`。本块把平凡特征项显式算出：

* `charSum_one`：`S(1, D) = q − Z(D)`；
* `kummer_affine_decomp'`：`N_aff(D) − q = Σ_{φ ≠ 1} S(φ, D)`；
* `zeroCount_le_degree`：`Z(D) ≤ deg D`（`D ≠ 0`）。

于是 Kummer 覆盖 `y^m = D(x)` 的逐层点数误差完全归约到**非平凡**扭特征
的和 `S(φ, D)`。蓝图缺口 2（高次 Stepanov 平方根界）要攻的就是这些和；
在此之前，任何"一般曲线 RH"的声称都必须显式引用这一未闭合输入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

noncomputable instance : DecidableEq (MulChar Fˣ ℂ) := Classical.decEq _

/-- `Xm F m` 的平凡元素。 -/
noncomputable def oneXm (F : Type*) [Field F] (m : ℕ) : Xm F m :=
  ⟨1, by simpa [kummerSubgroup] using one_pow m⟩

/-- 平凡特征的迹和：`S(1, D) = q − Z(D)`。 -/
theorem charSum_one (D : F[X]) :
    charSum (1 : MulChar Fˣ ℂ) D =
      (Fintype.card F : ℂ) - ((Finset.univ.filter (fun x => D.eval x = 0)).card : ℂ) := by
  classical
  unfold charSum
  have h1 : ∀ x : F, (if h : D.eval x = 0 then (0 : ℂ)
      else ((1 : MulChar Fˣ ℂ) (Units.mk0 (D.eval x) h) : ℂ)) =
      if D.eval x = 0 then (0 : ℂ) else 1 := by
    intro x
    by_cases hx : D.eval x = 0
    · rw [dif_pos hx, if_pos hx]
    · rw [dif_neg hx, if_neg hx]
      exact MulChar.one_apply ⟨Units.mk (Units.mk0 (D.eval x) hx) (Units.mk0 (D.eval x) hx)⁻¹
        (by simp) (by simp), rfl⟩
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  have h2 : (∑ x : F, if D.eval x = 0 then (0 : ℂ) else 1) =
      (∑ x : F, (1 : ℂ)) - ∑ x ∈ Finset.univ.filter (fun x => D.eval x = 0), (1 : ℂ) := by
    classical
    have heq : (∑ x : F, if D.eval x = 0 then (0 : ℂ) else 1) =
        ∑ x ∈ Finset.univ.filter (fun x => ¬ D.eval x = 0), (1 : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : D.eval x = 0 <;> simp [hx]
    have hsdiff : Finset.univ.filter (fun x : F => ¬ D.eval x = 0) =
        Finset.univ \ Finset.univ.filter (fun x => D.eval x = 0) := by
      ext x
      simp [Finset.mem_sdiff]
    have hsplit : (∑ x ∈ Finset.univ \ Finset.univ.filter (fun x => D.eval x = 0), (1 : ℂ)) +
        (∑ x ∈ Finset.univ.filter (fun x => D.eval x = 0), (1 : ℂ)) =
        ∑ x : F, (1 : ℂ) :=
      Finset.sum_sdiff (f := fun _ => (1 : ℂ))
        (Finset.filter_subset (fun x : F => D.eval x = 0) Finset.univ)
    rw [heq, hsdiff, ← hsplit]
    ring
  rw [h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  rw [← Nat.cast_id (Fintype.card F), ← Nat.cast_id (Finset.card Finset.univ)]
  simp

/-- **Kummer 点数误差分解**：`N_aff(D) − q = Σ_{φ ≠ 1} S(φ, D)`。 -/
theorem kummer_affine_decomp' (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) (D : F[X]) :
    (NaffK m D : ℂ) - (Fintype.card F : ℂ) =
      ∑ φ ∈ (Finset.univ : Finset (Xm F m)).erase (oneXm F m), charSum φ.1 D := by
  classical
  have hd := kummer_affine_decomp hm hm0 D
  have hsplit : (∑ φ : Xm F m, charSum φ.1 D) =
      charSum (1 : MulChar Fˣ ℂ) D +
      ∑ φ ∈ Finset.erase (Finset.univ : Finset (Xm F m)) (oneXm F m), charSum φ.1 D := by
    classical
    have hsum : (∑ φ ∈ ({oneXm F m} : Finset (Xm F m)), charSum φ.1 D) +
        ∑ φ ∈ Finset.erase (Finset.univ : Finset (Xm F m)) (oneXm F m), charSum φ.1 D =
        ∑ φ : Xm F m, charSum φ.1 D := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Xm F m))
        (fun φ : Xm F m => charSum φ.1 D) (Finset.mem_univ (oneXm F m))
      simpa [add_comm, Finset.sum_singleton] using h
    rw [← hsum]
    rw [Finset.sum_singleton]
    rfl
  rw [hd, hsplit, charSum_one]
  ring

/-- 分歧纤维大小：`Z(D) ≤ deg D`（`D ≠ 0`）。 -/
theorem zeroCount_le_degree {D : F[X]} (hD : D ≠ 0) :
    (Finset.univ.filter (fun x => D.eval x = 0)).card ≤ D.natDegree := by
  classical
  have : (Finset.univ.filter (fun x : F => D.eval x = 0)) = D.roots.toFinset := by
    ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD]
    exact Iff.rfl
  rw [this]
  have hle : D.roots.toFinset.card ≤ D.roots.card := by
    rw [Multiset.card_toFinset]
    exact Multiset.card_le_card (Multiset.dedup_le _)
  exact hle.trans (Polynomial.card_roots' D)

end Kummer
end FormalDerivativeRiemann
