import FormalDerivativeRiemann.OddCharRecurrence

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 特征根 `ρ = -J(ψ,η)`

把 `Sq_sq_le_of_mod_four_one` 内部的四次特征与 Jacobi 和抽成独立定义：

* `unitGen`：单位群生成元（选择）；
* `psiQuartic`：把生成元送到 `i` 的四次特征，`ψ² = η`；
* `rho`：`ρ = -J(ψ,η)`。

主要性质：

* `rho_root`：`ρ² + S_q ρ + q = 0`；
* `rho_mul_conj`：`ρ · conj ρ = q`；
* `rho_add_conj`：`ρ + conj ρ = -S_q`；
* `BQ_eq_rho`：**精确公式** `E_j = -(ρ^j + conj(ρ)^j)`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section Rho

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-! ## 生成元与四次特征 -/

/-- 单位群的一个生成元（选择）。 -/
noncomputable def unitGen : Fˣ := Classical.choose (IsCyclic.exists_generator (α := Fˣ))

theorem mem_zpowers_unitGen : ∀ x : Fˣ, x ∈ Subgroup.zpowers (unitGen F) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := Fˣ))

theorem i_mem_rootsOfUnity (h4 : 4 ∣ Fintype.card F - 1) :
    Units.mk0 Complex.I (by simp) ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
  rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
    Units.val_mk0, Fintype.card_units]
  obtain ⟨m, hm⟩ := h4
  rw [hm, pow_mul, I_pow_four, one_pow]

/-- 四次特征：把生成元送到 `i`。 -/
noncomputable def psiQuartic (h4 : 4 ∣ Fintype.card F - 1) : MulChar F ℂ :=
  MulChar.ofRootOfUnity (M := F) (R := ℂ) (ζ := Units.mk0 Complex.I (by simp))
    (i_mem_rootsOfUnity F h4) (mem_zpowers_unitGen F)

theorem psiQuartic_gen (h4 : 4 ∣ Fintype.card F - 1) :
    psiQuartic F h4 ((unitGen F : Fˣ) : F) = Complex.I := by
  have h := MulChar.ofRootOfUnity_spec (i_mem_rootsOfUnity F h4) (mem_zpowers_unitGen F)
  simpa [psiQuartic] using h

theorem mulChar_apply_pow_gen (χ : MulChar F ℂ) (k : ℕ) :
    χ (((unitGen F : Fˣ) : F) ^ k) = χ ((unitGen F : Fˣ) : F) ^ k := by
  rw [← Units.val_pow_eq_pow_val (unitGen F) k,
    ← MulChar.coe_toUnitHom χ ((unitGen F) ^ k), map_pow,
    Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]

theorem mulChar_apply_of_pow_gen (χ : MulChar F ℂ) (u : Fˣ) (n : ℕ)
    (hn : (unitGen F) ^ n = u) : χ (u : F) = χ ((unitGen F : Fˣ) : F) ^ n := by
  subst hn
  rw [Units.val_pow_eq_pow_val]
  exact mulChar_apply_pow_gen F χ n

theorem unitGen_pow_exists (u : Fˣ) : ∃ n : ℕ, (unitGen F) ^ n = u :=
  (Submonoid.mem_powers_iff u (unitGen F)).mp
    (mem_powers_iff_mem_zpowers.mpr (mem_zpowers_unitGen F u))

theorem unitGen_order : orderOf (unitGen F) = Fintype.card F - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_unitGen F),
    Nat.card_eq_fintype_card, Fintype.card_units]

theorem unitGen_not_square (hF : ringChar F ≠ 2) : ¬ IsSquare ((unitGen F : Fˣ) : F) := by
  rintro ⟨b, hb⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have h2m : 2 * (Fintype.card F / 2) = Fintype.card F - 1 :=
    Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hF)
  have h1 : (unitGen F) ^ (Fintype.card F / 2) = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    calc ((unitGen F : Fˣ) : F) ^ (Fintype.card F / 2)
        = (b * b) ^ (Fintype.card F / 2) := by rw [hb]
      _ = b ^ (2 * (Fintype.card F / 2)) := by rw [mul_pow, ← pow_add, ← two_mul]
      _ = b ^ (Fintype.card F - 1) := by rw [h2m]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one b hb0
  have h2 : orderOf (unitGen F) ∣ Fintype.card F / 2 := orderOf_dvd_of_pow_eq_one h1
  rw [unitGen_order F] at h2
  have hpos : 0 < Fintype.card F / 2 :=
    Nat.div_pos Fintype.one_lt_card (by norm_num)
  have hlt : Fintype.card F / 2 < Fintype.card F - 1 := by
    rw [← h2m]
    omega
  have := Nat.le_of_dvd hpos h2
  omega

theorem etaC_unitGen (hF : ringChar F ≠ 2) : etaC F ((unitGen F : Fˣ) : F) = -1 := by
  rw [etaC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr (unitGen_not_square F hF)]
  norm_num

theorem psiQuartic_sq (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    psiQuartic F h4 ^ 2 = etaC F := by
  refine MulChar.ext (fun u => ?_)
  obtain ⟨n, hn⟩ := unitGen_pow_exists F u
  rw [MulChar.pow_apply_coe, mulChar_apply_of_pow_gen F (psiQuartic F h4) u n hn,
    mulChar_apply_of_pow_gen F (etaC F) u n hn, psiQuartic_gen F h4, etaC_unitGen F hF]
  exact (neg_one_pow_eq_I_sq n).symm

theorem psiQuartic_apply_sq (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) (t : F) :
    etaC F t = psiQuartic F h4 t ^ 2 := by
  rw [← psiQuartic_sq F hF h4, MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0)]

theorem psiQuartic_ne_one (h4 : 4 ∣ Fintype.card F - 1) : psiQuartic F h4 ≠ 1 := by
  intro h
  have h1 : psiQuartic F h4 ((unitGen F : Fˣ) : F) = 1 := by
    rw [h]; exact MulChar.one_apply (unitGen F).isUnit
  rw [psiQuartic_gen F h4] at h1
  have := congrArg Complex.im h1
  simp at this

theorem etaC_ne_one' (hF : ringChar F ≠ 2) : etaC F ≠ 1 := by
  intro h
  have h1 : etaC F ((unitGen F : Fˣ) : F) = 1 := by
    rw [h]; exact MulChar.one_apply (unitGen F).isUnit
  rw [etaC_unitGen F hF] at h1
  norm_num at h1

theorem psiQuartic_mul_etaC_ne_one (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    psiQuartic F h4 * etaC F ≠ 1 := by
  intro h
  have h1 : (psiQuartic F h4 * etaC F) ((unitGen F : Fˣ) : F) = 1 := by
    rw [h]; exact MulChar.one_apply (unitGen F).isUnit
  rw [MulChar.mul_apply, psiQuartic_gen F h4, etaC_unitGen F hF] at h1
  have := congrArg Complex.im h1
  simp at this

theorem etaC_inv_self' : (etaC F)⁻¹ = etaC F :=
  inv_eq_of_mul_eq_one_right (etaC_mul_self (F := F))

theorem psiQuartic_inv (h4 : 4 ∣ Fintype.card F - 1) :
    (psiQuartic F h4)⁻¹ = psiQuartic F h4 ^ 3 := by
  have h4mul : psiQuartic F h4 ^ 3 * psiQuartic F h4 = 1 := by
    refine MulChar.ext (fun u => ?_)
    obtain ⟨n, hn⟩ := unitGen_pow_exists F u
    rw [MulChar.mul_apply, MulChar.pow_apply_coe,
      mulChar_apply_of_pow_gen F (psiQuartic F h4) u n hn, psiQuartic_gen F h4,
      MulChar.one_apply u.isUnit, ← pow_succ, show 3 + 1 = 4 from rfl, I_pow_pow_four n]
  exact (eq_inv_of_mul_eq_one_left h4mul).symm

theorem psiQuartic_inv_apply (h4 : 4 ∣ Fintype.card F - 1) (x : F) :
    (psiQuartic F h4)⁻¹ x = psiQuartic F h4 x ^ 3 := by
  rw [psiQuartic_inv F h4, MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0)]

theorem conj_psiQuartic (h4 : 4 ∣ Fintype.card F - 1) (x : F) :
    (starRingEnd ℂ) (psiQuartic F h4 x) = psiQuartic F h4 x ^ 3 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero]
    simp
  · obtain ⟨n, hn⟩ := unitGen_pow_exists F (isUnit_iff_ne_zero.mpr hx).unit
    have hxu : psiQuartic F h4 x = Complex.I ^ n := by
      rw [← IsUnit.unit_spec (isUnit_iff_ne_zero.mpr hx)]
      rw [mulChar_apply_of_pow_gen F (psiQuartic F h4) _ n hn, psiQuartic_gen F h4]
    rw [hxu, map_pow]
    have hI : (starRingEnd ℂ) Complex.I = (-1) * Complex.I := by
      rw [Complex.conj_I]; ring
    rw [hI, mul_pow, neg_one_pow_eq_I_sq, ← pow_succ]

theorem conj_etaC (x : F) : (starRingEnd ℂ) (etaC F x) = etaC F x := by
  rw [etaC_apply]
  exact map_intCast (starRingEnd ℂ) (quadraticChar F x)

theorem etaC_neg_one (hF : ringChar F ≠ 2) (hmod : Fintype.card F % 4 = 1) :
    etaC F (-1) = 1 := by
  rw [etaC_apply, quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
  have h2 : ¬ (Fintype.card F % 2 = 0) := by omega
  simp [h2, hmod]

/-! ## 特征根 `ρ = -J(ψ,η)` -/

/-- **特征根** `ρ = -J(ψ,η)`。 -/
noncomputable def rho (h4 : 4 ∣ Fintype.card F - 1) : ℂ :=
  -jacobiSum (psiQuartic F h4) (etaC F)

theorem conj_rho (h4 : 4 ∣ Fintype.card F - 1) :
    (starRingEnd ℂ) (rho F h4) = -jacobiSum ((psiQuartic F h4)⁻¹) (etaC F) := by
  unfold rho
  rw [map_neg]
  congr 1
  simp only [jacobiSum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conj_psiQuartic F h4 x, conj_etaC F (1 - x), psiQuartic_inv_apply F h4 x]

theorem rho_mul_conj (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    rho F h4 * (starRingEnd ℂ) (rho F h4) = (Fintype.card F : ℂ) := by
  rw [conj_rho F h4]
  unfold rho
  obtain ⟨nF, hpF, hcF⟩ := FiniteField.card F (ringChar F)
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact fun h => hpF.ne_zero h.symm
  have huv := jacobiSum_mul_jacobiSum_inv (F := F) (F' := ℂ) hchar
    (χ := psiQuartic F h4) (φ := etaC F)
    (psiQuartic_ne_one F h4) (etaC_ne_one' F hF) (psiQuartic_mul_etaC_ne_one F hF h4)
  rw [etaC_inv_self'] at huv
  calc -(jacobiSum (psiQuartic F h4) (etaC F))
        * -(jacobiSum ((psiQuartic F h4)⁻¹) (etaC F))
      = jacobiSum (psiQuartic F h4) (etaC F)
          * jacobiSum ((psiQuartic F h4)⁻¹) (etaC F) := by ring
    _ = (Fintype.card F : ℂ) := huv

/-- `S_q` 是两个 Jacobi 和之和。 -/
theorem Sq_eq_two_jacobiSums (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    ((Sq F : ℤ) : ℂ) = jacobiSum (psiQuartic F h4) (etaC F)
      + jacobiSum ((psiQuartic F h4)⁻¹) (etaC F) := by
  have hmod : Fintype.card F % 4 = 1 := by
    obtain ⟨m, hm⟩ := h4
    have hc : Fintype.card F = 4 * m + 1 := by
      have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
      omega
    rw [hc]
    omega
  have hη1 : etaC F (-1) = 1 := etaC_neg_one F hF hmod
  have h1 : ((Sq F : ℤ) : ℂ) = ∑ t : F, etaC F (t ^ 3 - t) := by
    unfold Sq
    push_cast
    exact Finset.sum_congr rfl fun t _ => (etaC_apply (t ^ 3 - t)).symm
  rw [h1]
  have hterm : ∀ t : F,
      etaC F (t ^ 3 - t) = psiQuartic F h4 (t ^ 2) * etaC F (t ^ 2 - 1) := by
    intro t
    calc etaC F (t ^ 3 - t) = etaC F t * etaC F (t ^ 2 - 1) := by
          rw [show t ^ 3 - t = t * (t ^ 2 - 1) by ring, map_mul]
      _ = psiQuartic F h4 t ^ 2 * etaC F (t ^ 2 - 1) := by
          rw [psiQuartic_apply_sq F hF h4 t]
      _ = psiQuartic F h4 (t ^ 2) * etaC F (t ^ 2 - 1) := by
          rw [show psiQuartic F h4 (t ^ 2) = psiQuartic F h4 t ^ 2 from by
            rw [sq, map_mul, sq]]
  rw [Finset.sum_congr rfl fun t _ => hterm t]
  rw [sum_comp_sq hF (fun v => psiQuartic F h4 v * etaC F (v - 1))]
  have hsplit : ∀ v : F, (etaC F v + 1) * (psiQuartic F h4 v * etaC F (v - 1))
      = psiQuartic F h4 v * etaC F (v - 1)
        + psiQuartic F h4 v * (etaC F v * etaC F (v - 1)) := by
    intro v; ring
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
  have hJ1 : (∑ v : F, psiQuartic F h4 v * etaC F (v - 1))
      = jacobiSum (psiQuartic F h4) (etaC F) := by
    rw [jacobiSum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show v - 1 = (-1) * (1 - v) by ring, map_mul, hη1, one_mul]
  have hJ2 : (∑ v : F, psiQuartic F h4 v * (etaC F v * etaC F (v - 1)))
      = jacobiSum ((psiQuartic F h4)⁻¹) (etaC F) := by
    rw [jacobiSum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show v - 1 = (-1) * (1 - v) by ring, map_mul, hη1, one_mul]
    have hψ3 : psiQuartic F h4 v * etaC F v = (psiQuartic F h4)⁻¹ v := by
      rw [psiQuartic_inv_apply F h4 v, psiQuartic_apply_sq F hF h4 v]
      ring
    rw [← hψ3]
    ring
  rw [hJ1, hJ2]

theorem rho_add_conj (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    rho F h4 + (starRingEnd ℂ) (rho F h4) = -((Sq F : ℤ) : ℂ) := by
  rw [conj_rho F h4]
  unfold rho
  rw [Sq_eq_two_jacobiSums F hF h4]
  ring

theorem rho_root (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) :
    rho F h4 ^ 2 + ((Sq F : ℤ) : ℂ) * rho F h4 + (Fintype.card F : ℂ) = 0 := by
  have hadd := rho_add_conj F hF h4
  have hmul := rho_mul_conj F hF h4
  have h1 : (starRingEnd ℂ) (rho F h4) = -((Sq F : ℤ) : ℂ) - rho F h4 := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hadd
  rw [h1] at hmul
  calc rho F h4 ^ 2 + ((Sq F : ℤ) : ℂ) * rho F h4 + (Fintype.card F : ℂ)
      = rho F h4 ^ 2 + ((Sq F : ℤ) : ℂ) * rho F h4
        + rho F h4 * (-((Sq F : ℤ) : ℂ) - rho F h4) := by rw [hmul]
    _ = 0 := by ring

/-- **精确公式**：`E_j = -(ρ^j + conj(ρ)^j)`，`ρ = -J(ψ,η)`。 -/
theorem BQ_eq_rho (hF : ringChar F ≠ 2) (h4 : 4 ∣ Fintype.card F - 1) (j : ℕ) (hj : 1 ≤ j) :
    BQ (chiQC F) j = -(rho F h4 ^ j + ((starRingEnd ℂ) (rho F h4)) ^ j) := by
  have hcf := BQ_closed_form (k := F) hF (rho_root F hF h4) j hj
  have hsecond : -((Sq F : ℤ) : ℂ) - rho F h4 = (starRingEnd ℂ) (rho F h4) := by
    have := rho_add_conj F hF h4
    linear_combination -this
  rw [hsecond] at hcf
  exact hcf

end Rho
