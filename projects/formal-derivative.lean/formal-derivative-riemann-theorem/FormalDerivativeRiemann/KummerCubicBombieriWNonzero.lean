import FormalDerivativeRiemann.KummerCubicBombieriDominance

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 辅助函数的非零性（逻辑块 S8b-3d3b）

`W = Σ_i (b_i − b'_i)·s_i^{p^E}` 在 `b ≠ b'` 时非零：
最高指标项由 `poleOrder_powFrob_smono3` 的精确次数与 `n < p^E` 严格支配，
再用 `poleOrder_sum_eq_of_dominant`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- 左乘零。 -/
theorem mul_zero_left (v : CFunc3 D) : mul (0 : CFunc3 D) v = 0 := by
  ext <;> simp [mul]

/-- `smono3` 的三型分解。 -/
theorem smono3_cases (i : ℕ) :
    (∃ a : ℕ, smono3 (D := D) i = ⟨X ^ a, 0, 0⟩)
      ∨ (∃ b : ℕ, smono3 (D := D) i = ⟨0, X ^ b, 0⟩)
      ∨ (∃ c : ℕ, smono3 (D := D) i = ⟨0, 0, X ^ c⟩) := by
  unfold smono3
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- 扭幂后的单项式非零。 -/
theorem powFrob_smono3_ne_zero (hD : D.natDegree = 4) {p k : ℕ} [Fact p.Prime]
    (he1 : 0 < p ^ k) (i : ℕ) :
    powFrob p k (smono3 (D := D) i) ≠ 0 := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  rcases smono3_cases (D := D) i with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨c, hc⟩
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

/-- **辅助函数非零**：`b ≠ b'` 时
`W = Σ_i (b_i − b'_i)·s_i^{p^E} ≠ 0`（`n < p^E` 的严格支配）。 -/
theorem Wof_sub_ne_zero (hD : D.natDegree = 4) (h3F : (3 : F) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p] {E n m : ℕ}
    (hE : 0 < p ^ E) (h3E : 3 ∣ p ^ E - 1) (hn8 : 8 ≤ n) (hn : n < p ^ E)
    (hm : 1 ≤ m) {b b'' : Fin m → Param3 F n} (hne : b ≠ b'') :
    Wof p E m (fun i => (b i).toCFunc D - (b'' i).toCFunc D) ≠ 0 := by
  classical
  set c : Fin m → CFunc3 D := fun i => (b i).toCFunc D - (b'' i).toCFunc D with hc
  show Wof p E m c ≠ 0
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext i
    exact Param3.toCFunc_injective D (sub_eq_zero.mp (hall i))
  have hc_bound : ∀ i, poleOrder (c i) ≤ n := by
    intro i
    have h1 : poleOrder ((b i).toCFunc D) ≤ n := Param3.poleOrder_toCFunc_le hD hn8 (b i)
    have h2 : poleOrder (-((b'' i).toCFunc D)) ≤ n :=
      (poleOrder_neg _).trans_le (Param3.poleOrder_toCFunc_le hD hn8 (b'' i))
    have hsub : c i = (b i).toCFunc D + (-((b'' i).toCFunc D)) := by
      simp [hc, sub_eq_add_neg]
    rw [hsub]
    exact (poleOrder_add_le hD _ _).trans (max_le h1 h2)
  set S := Finset.univ.filter (fun i : Fin m => c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc_ne
    exact ⟨i, by simp [hS, hi]⟩
  set i₀ := S.max' hSne with hi₀
  have hi₀S : i₀ ∈ S := Finset.max'_mem S hSne
  have hle : ∀ i ∈ S, i ≤ i₀ := fun i hi => Finset.le_max' S i hi
  have hc0 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hW_subset : Wof p E m c
      = ∑ i ∈ S, mul (c i) (powFrob p E (smono3 (D := D) (i : ℕ))) := by
    rw [Wof, ← Finset.sum_subset
      (Finset.filter_subset (fun i => c i ≠ 0) (Finset.univ : Finset (Fin m))) ?_]
    intro i _ hi
    have hci : c i = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [hci, mul_zero_left]
  have hc_norm : normPoly (c i₀) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff hD h3F (c i₀)).mp h0
    exact hc0 (ext hA hB hC)
  have hpow_ne : powFrob p E (smono3 (D := D) (i₀ : ℕ)) ≠ 0 :=
    powFrob_smono3_ne_zero (D := D) hD hE _
  have hpow_norm : normPoly (powFrob p E (smono3 (D := D) (i₀ : ℕ))) ≠ 0 := by
    intro h0
    obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff hD h3F _).mp h0
    exact hpow_ne (ext hA hB hC)
  have htop_ne : normPoly (mul (c i₀) (powFrob p E (smono3 (D := D) (i₀ : ℕ)))) ≠ 0 := by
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
    have htop_eq : poleOrder (mul (c i₀) (powFrob p E (smono3 (D := D) (i₀ : ℕ))))
        = poleOrder (c i₀) + p ^ E * smonoWeight (i₀ : ℕ) := by
      rw [poleOrder_mul_eq hc_norm hpow_norm,
        poleOrder_powFrob_smono3 (D := D) hD hE h3E]
    have hdom : ∀ i ∈ S, i ≠ i₀ →
        poleOrder (mul (c i) (powFrob p E (smono3 (D := D) (i : ℕ))))
          < poleOrder (mul (c i₀) (powFrob p E (smono3 (D := D) (i₀ : ℕ)))) := by
      intro i hiS hii
      have hlt : i < i₀ := lt_of_le_of_ne (hle i hiS) hii
      have hlt' : (i : ℕ) < (i₀ : ℕ) := hlt
      have hwi : smonoWeight (i : ℕ) < smonoWeight (i₀ : ℕ) :=
        smonoWeight_strictMono hlt'
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
      have hcin : normPoly (c i) ≠ 0 := by
        intro h0
        obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff hD h3F (c i)).mp h0
        exact hci (ext hA hB hC)
      have hpne : powFrob p E (smono3 (D := D) (i : ℕ)) ≠ 0 :=
        powFrob_smono3_ne_zero (D := D) hD hE _
      have hpn : normPoly (powFrob p E (smono3 (D := D) (i : ℕ))) ≠ 0 := by
        intro h0
        obtain ⟨hA, hB, hC⟩ := (normPoly_eq_zero_iff hD h3F _).mp h0
        exact hpne (ext hA hB hC)
      have hieq : poleOrder (mul (c i) (powFrob p E (smono3 (D := D) (i : ℕ))))
          = poleOrder (c i) + p ^ E * smonoWeight (i : ℕ) := by
        rw [poleOrder_mul_eq hcin hpn,
          poleOrder_powFrob_smono3 (D := D) hD hE h3E]
      rw [hieq, htop_eq]
      have hcb := hc_bound i
      have hw1 : smonoWeight (i : ℕ) + 1 ≤ smonoWeight (i₀ : ℕ) := hwi
      calc poleOrder (c i) + p ^ E * smonoWeight (i : ℕ)
          < p ^ E + p ^ E * smonoWeight (i : ℕ) := by omega
        _ = p ^ E * (smonoWeight (i : ℕ) + 1) := by ring
        _ ≤ p ^ E * smonoWeight (i₀ : ℕ) := Nat.mul_le_mul_left _ hw1
        _ ≤ poleOrder (c i₀) + p ^ E * smonoWeight (i₀ : ℕ) := Nat.le_add_left _ _
    have hWdom := poleOrder_sum_eq_of_dominant hD S
      (fun i => mul (c i) (powFrob p E (smono3 (D := D) (i : ℕ)))) hi₀S hdom
    have hWpole : poleOrder (Wof p E m c)
        = poleOrder (mul (c i₀) (powFrob p E (smono3 (D := D) (i₀ : ℕ)))) := by
      rw [hW_subset]
      exact hWdom
    have hpos : 0 < poleOrder (mul (c i₀) (powFrob p E (smono3 (D := D) (i₀ : ℕ)))) := by
      rw [htop_eq]
      have hwpos : 0 < smonoWeight (i₀ : ℕ) := by
        have h0 : smonoWeight 0 < smonoWeight (i₀ : ℕ) :=
          smonoWeight_strictMono hi0pos
        rwa [smonoWeight_zero] at h0
      exact Nat.add_pos_right _ (Nat.mul_pos hE hwpos)
    intro hzero
    rw [hzero, poleOrder_zero] at hWpole
    omega

end CFunc3

end FormalDerivativeRiemann
