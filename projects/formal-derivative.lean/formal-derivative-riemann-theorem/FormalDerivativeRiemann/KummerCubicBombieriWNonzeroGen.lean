import FormalDerivativeRiemann.KummerCubicBombieriFrobMonoGen
import FormalDerivativeRiemann.KummerCubicBombieriDominanceGen
import FormalDerivativeRiemann.KummerCubicBombieriDeltaGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 辅助函数的非零性：任意次数（逻辑块 S25）

把 S8b-3d3b 的 `Wof_sub_ne_zero` 从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）：

`W = Σ_i (b_i − b'_i)·s_i^{p^E}` 在 `b ≠ b'` 时非零：
最高指标项由 `poleOrder_powFrob_smono3Gen` 的精确次数 `p^E·w_i` 与
`n < p^E` 严格支配（`w_i` 严格递增），再用 `poleOrder_sum_eq_of_dominant_gen`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- 左乘零。 -/
theorem mul_zero_left_gen (v : CFunc3 D) : mul (0 : CFunc3 D) v = 0 := by
  ext <;> simp [mul]

/-- 扭幂后的单项式非零（任意 `d`）。 -/
theorem powFrob_smono3Gen_ne_zero {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    {p k : ℕ} [Fact p.Prime] (he1 : 0 < p ^ k) (i : ℕ) :
    powFrob p k (smono3Gen (D := D) d i) ≠ 0 := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  rcases smono3Gen_cases (D := D) d i with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨c, hc⟩
  · rw [ha]
    intro h
    have hB := congrArg CFunc3.A h
    have hcomp : (powFrob p k (⟨X ^ a, 0, 0⟩ : CFunc3 D)).A
        = (X ^ a) ^ (p ^ k) := rfl
    rw [hcomp, zero_A] at hB
    exact (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hB
  · rw [hb]
    intro h
    have hB := congrArg CFunc3.B h
    have hcomp : (powFrob p k (⟨0, X ^ b, 0⟩ : CFunc3 D)).B
        = D ^ ((p ^ k - 1) / 3) * (X ^ b) ^ (p ^ k) := rfl
    rw [hcomp, zero_B] at hB
    exact (mul_ne_zero (pow_ne_zero _ hD0)
      (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))) hB
  · rw [hc]
    intro h
    have hB := congrArg CFunc3.C h
    have hcomp : (powFrob p k (⟨0, 0, X ^ c⟩ : CFunc3 D)).C
        = D ^ (2 * ((p ^ k - 1) / 3)) * (X ^ c) ^ (p ^ k) := rfl
    rw [hcomp, zero_C] at hB
    exact (mul_ne_zero (pow_ne_zero _ hD0)
      (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))) hB

/-- **辅助函数非零（任意 `d`）**：`b ≠ b'` 时
`W = Σ_i (b_i − b'_i)·s_i^{p^E} ≠ 0`（`n < p^E` 的严格支配）。 -/
theorem WofGen_sub_ne_zero {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    (h3F : (3 : F) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p] {E n m : ℕ}
    (hE : 0 < p ^ E) (h3E : 3 ∣ p ^ E - 1) (hn2d : 2 * d ≤ n) (hn : n < p ^ E)
    (hm : 1 ≤ m) {b b'' : Fin m → Param3Gen F d n} (hne : b ≠ b'') :
    WofGen (D := D) p d E m (fun i => (b i).toCFunc D - (b'' i).toCFunc D) ≠ 0 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  set c : Fin m → CFunc3 D := fun i => (b i).toCFunc D - (b'' i).toCFunc D with hc
  show WofGen p d E m c ≠ 0
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext i
    exact Param3Gen.toCFunc_injective D (sub_eq_zero.mp (hall i))
  have hc_bound : ∀ i, poleOrder (c i) ≤ n := by
    intro i
    have h1 : poleOrder ((b i).toCFunc D) ≤ n :=
      Param3Gen.poleOrder_toCFunc_le hD hd hn2d (b i)
    have h2 : poleOrder (-((b'' i).toCFunc D)) ≤ n :=
      (poleOrder_neg _).trans_le (Param3Gen.poleOrder_toCFunc_le hD hd hn2d (b'' i))
    have hsub : c i = (b i).toCFunc D + (-((b'' i).toCFunc D)) := by
      simp [hc, sub_eq_add_neg]
    rw [hsub]
    exact (poleOrder_add_le_gen hD hd _ _).trans (max_le h1 h2)
  set S := Finset.univ.filter (fun i : Fin m => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc_ne
    exact ⟨i, by simp [hS, hi]⟩
  set i₀ := S.max' hSne with hi₀
  have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
  have hle : ∀ i ∈ S, i ≤ i₀ := fun i hi => Finset.le_max' S i hi
  have hc0 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hW_subset : WofGen p d E m c
      = ∑ i ∈ S, mul (c i) (powFrob p E (smono3Gen (D := D) d (i : ℕ))) := by
    rw [WofGen, ← Finset.sum_subset
      (Finset.filter_subset (fun i => c i ≠ 0) (Finset.univ : Finset (Fin m))) ?_]
    intro i _ hi
    have hci : c i = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [hci, mul_zero_left_gen]
  have hc_norm : normPoly (c i₀) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff_gen hD hD0 hd h3F (c i₀)).mp h0
    exact hc0 (ext hA hB hC)
  have hpow_ne : powFrob p E (smono3Gen (D := D) d (i₀ : ℕ)) ≠ 0 :=
    powFrob_smono3Gen_ne_zero (D := D) hD hd hE _
  have hpow_norm : normPoly (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ))) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff_gen hD hD0 hd h3F _).mp h0
    exact hpow_ne (ext hA hB hC)
  have htop_ne : normPoly (mul (c i₀) (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ)))) ≠ 0 := by
    rw [normPoly_mul]
    exact mul_ne_zero hc_norm hpow_norm
  by_cases hi₀0 : (i₀ : ℕ) = 0
  · have hsingle : S = {i₀} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hi₀S, ?_⟩
      intro i hiS
      have hle' : (i : ℕ) ≤ (i₀ : ℕ) := hle i hiS
      exact Fin.ext (by omega)
    rw [hW_subset, hsingle, Finset.sum_singleton]
    intro hzero
    apply htop_ne
    rw [hzero]
    simp [normPoly]
  · have hi0pos : 1 ≤ (i₀ : ℕ) := by omega
    have htop_eq : poleOrder (mul (c i₀) (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ))))
        = poleOrder (c i₀) + p ^ E * smonoWeightGen d (i₀ : ℕ) := by
      rw [poleOrder_mul_eq hc_norm hpow_norm,
        poleOrder_powFrob_smono3Gen (D := D) hD hd hE h3E]
    have hdom : ∀ i ∈ S, i ≠ i₀ →
        poleOrder (mul (c i) (powFrob p E (smono3Gen (D := D) d (i : ℕ))))
          < poleOrder (mul (c i₀) (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ)))) := by
      intro i hiS hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hlt' : (i : ℕ) < (i₀ : ℕ) := hlt
      have hwi : smonoWeightGen d (i : ℕ) < smonoWeightGen d (i₀ : ℕ) :=
        smonoWeightGen_lt hd hlt'
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
      have hcin : normPoly (c i) ≠ 0 := by
        intro h0
        obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff_gen hD hD0 hd h3F (c i)).mp h0
        exact hci (ext hA hB hC)
      have hpne : powFrob p E (smono3Gen (D := D) d (i : ℕ)) ≠ 0 :=
        powFrob_smono3Gen_ne_zero (D := D) hD hd hE _
      have hpn : normPoly (powFrob p E (smono3Gen (D := D) d (i : ℕ))) ≠ 0 := by
        intro h0
        obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff_gen hD hD0 hd h3F _).mp h0
        exact hpne (ext hA hB hC)
      have hieq : poleOrder (mul (c i) (powFrob p E (smono3Gen (D := D) d (i : ℕ))))
          = poleOrder (c i) + p ^ E * smonoWeightGen d (i : ℕ) := by
        rw [poleOrder_mul_eq hcin hpn,
          poleOrder_powFrob_smono3Gen (D := D) hD hd hE h3E]
      rw [hieq, htop_eq]
      have hcb := hc_bound i
      have hw1 : smonoWeightGen d (i : ℕ) + 1 ≤ smonoWeightGen d (i₀ : ℕ) := hwi
      calc poleOrder (c i) + p ^ E * smonoWeightGen d (i : ℕ)
          < p ^ E + p ^ E * smonoWeightGen d (i : ℕ) := by omega
        _ = p ^ E * (smonoWeightGen d (i : ℕ) + 1) := by ring
        _ ≤ p ^ E * smonoWeightGen d (i₀ : ℕ) := Nat.mul_le_mul_left _ hw1
        _ ≤ poleOrder (c i₀) + p ^ E * smonoWeightGen d (i₀ : ℕ) := Nat.le_add_left _ _
    have hWdom := poleOrder_sum_eq_of_dominant_gen hD hd S
      (fun i => mul (c i) (powFrob p E (smono3Gen (D := D) d (i : ℕ)))) hi₀S hdom
    have hWpole : poleOrder (WofGen p d E m c)
        = poleOrder (mul (c i₀) (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ)))) := by
      rw [hW_subset]
      exact hWdom
    have hpos : 0 < poleOrder (mul (c i₀) (powFrob p E (smono3Gen (D := D) d (i₀ : ℕ)))) := by
      rw [htop_eq]
      have hwpos : 0 < smonoWeightGen d (i₀ : ℕ) := by
        have h0 : smonoWeightGen d 0 < smonoWeightGen d (i₀ : ℕ) :=
          smonoWeightGen_lt hd hi0pos
        omega
      exact Nat.add_pos_right _ (Nat.mul_pos hE hwpos)
    intro hzero
    rw [hzero, poleOrder_zero] at hWpole
    omega

end CFunc3

end FormalDerivativeRiemann
