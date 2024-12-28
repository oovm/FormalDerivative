import FormalDerivativeRiemann.SplittingBias
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 任意奇素数幂上的仿射点数误差

固定曲线 `y² = x³ - x`（与原曲线的平移 `t = x - 1` 等价）。对任意奇特征有限域 `F`
（`#F = q`）令

`Sq F = ∑ t, η(t³ - t) = N_aff(q) - q`，

其中 `η = quadraticChar F` 是二次特征。本文件证明：

* `Sq_eq_zero_of_mod_four_three`：`q ≡ 3 (mod 4)` 时 `Sq F = 0`；
* `Sq_sq_le_of_mod_four_one`：`q ≡ 1 (mod 4)` 时 `Sq F ^ 2 ≤ 4 * q`；
* `Sq_sq_le`：对任意奇 `q`，`Sq F ^ 2 ≤ 4 * q`。

`q ≡ 1 (mod 4)` 分支走四次特征 + Jacobi 和：取把生成元送到 `i` 的乘法特征 `ψ`
（从而 `ψ² = η`），按 `v = t²` 分组得 `Sq = J(ψ,η) + J(ψ⁻¹,η)`，再用 mathlib 的
`jacobiSum_mul_jacobiSum_inv`（`J(ψ,η)·J(ψ⁻¹,η) = q`）与共轭关系
`J(ψ⁻¹,η) = conj J(ψ,η)` 收尾：`Sq² = J² + 2q + J'²`，故 `|Sq|² ≤ q + 2q + q = 4q`。
-/

namespace FormalDerivativeRiemann

open Finset MulChar

/-! ## 仿射点数误差 -/

/-- 曲线 `y² = x³ - x` 的仿射点数误差 `S_q = N_aff(q) - q`。 -/
noncomputable def Sq (F : Type*) [Field F] [Fintype F] [DecidableEq F] : ℤ :=
  ∑ t : F, quadraticChar F (t ^ 3 - t)

/-- `q ≡ 3 (mod 4)` 时仿射点数误差为零。 -/
theorem Sq_eq_zero_of_mod_four_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h4 : Fintype.card F % 4 = 3) : Sq F = 0 := by
  unfold Sq
  refine quadraticChar_sum_comp_eq_zero_of_odd ?_ ?_
  · intro hsq
    exact (FiniteField.isSquare_neg_one_iff.mp hsq) h4
  · intro x
    ring

/-- 仿射点数 `N_aff(q) = q + S_q`。 -/
theorem card_curve_aff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ((univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 3 - p.1)).card : ℤ)
      = Fintype.card F + Sq F := by
  classical
  have hcard : ∀ x : F, ((univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar F (x ^ 3 - x) + 1 := by
    intro x
    simpa [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF (x ^ 3 - x)
  have hsplit : (univ.filter (fun p : F × F => p.2 ^ 2 = p.1 ^ 3 - p.1)).card
      = ∑ x : F, (univ.filter (fun y : F => y ^ 2 = x ^ 3 - x)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ =>
      (Finset.card_filter (s := (univ : Finset F)) (p := fun y : F => y ^ 2 = x ^ 3 - x)).symm
  rw [hsplit, Nat.cast_sum]
  simp_rw [hcard]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Sq
  ring

/-! ## 复值二次特征 -/

/-- 把二次特征看作复值乘法特征。 -/
noncomputable def etaC (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem etaC_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    etaC F x = ((quadraticChar F x : ℤ) : ℂ) :=
  MulChar.ringHomComp_apply (quadraticChar F) (Int.castRingHom ℂ) x

theorem etaC_mul_self {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    etaC F * etaC F = 1 := by
  classical
  refine MulChar.ext (fun u => ?_)
  rw [MulChar.mul_apply, MulChar.one_apply u.isUnit, etaC_apply]
  rcases quadraticChar_dichotomy (Units.ne_zero u) with h | h <;> rw [h] <;> norm_num

/-! ## 基本引理：四次单位根与平方分组 -/

/-- 四次单位根的共轭等于其逆。 -/
theorem conj_eq_inv_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : (starRingEnd ℂ) z = z⁻¹ := by
  have h2 : z ^ 2 = 1 ∨ z ^ 2 = -1 := by
    have h : (z ^ 2) ^ 2 = 1 := by rw [← pow_mul, show 2 * 2 = 4 from rfl, hz]
    exact sq_eq_one_iff.mp h
  rcases h2 with h | h
  · rcases sq_eq_one_iff.mp h with h' | h'
    · rw [h']; simp
    · rw [h']; simp
  · have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
      have h1 : (z - Complex.I) * (z + Complex.I) = z ^ 2 + 1 := by
        linear_combination (-1 : ℂ) * Complex.I_mul_I
      rw [h1, h]; ring
    rcases mul_eq_zero.mp hfac with h' | h'
    · have hz' : z = Complex.I := by linear_combination h'
      subst hz'
      simp [Complex.inv_I]
    · have hz' : z = -Complex.I := by linear_combination h'
      subst hz'
      simp [Complex.inv_I]

theorem I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  have h2 : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, neg_one_sq]

theorem I_pow_pow_four (k : ℕ) : ((Complex.I : ℂ) ^ k) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm k 4, pow_mul, I_pow_four, one_pow]

/-- `(-1)^k = (i^k)²`。 -/
theorem neg_one_pow_eq_I_sq (k : ℕ) : ((-1 : ℂ) ^ k) = (Complex.I ^ k) ^ 2 := by
  rw [← Complex.I_mul_I, mul_pow, sq]

/-- 按平方值分组求和：`Σ_t f(t²) = Σ_v (η(v)+1) f(v)`。 -/
theorem sum_comp_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : F → ℂ) :
    (∑ t : F, f (t ^ 2)) = ∑ v : F, (etaC F v + 1) * f v := by
  classical
  have hcard : ∀ v : F, ((univ.filter (fun t : F => t ^ 2 = v)).card : ℂ) = etaC F v + 1 := by
    intro v
    have h : ((univ.filter (fun t : F => t ^ 2 = v)).card : ℤ) = quadraticChar F v + 1 := by
      simpa [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF v
    have hnn : ((univ.filter (fun t : F => t ^ 2 = v)).card : ℂ)
        = (((univ.filter (fun t : F => t ^ 2 = v)).card : ℤ) : ℂ) :=
      (Int.cast_natCast _).symm
    rw [hnn, h, etaC_apply]
    push_cast
    ring
  calc (∑ t : F, f (t ^ 2))
      = ∑ v : F, ∑ t ∈ univ.filter (fun t : F => t ^ 2 = v), f (t ^ 2) :=
        (Finset.sum_fiberwise (s := (univ : Finset F)) (g := fun t : F => t ^ 2)
          (f := fun t : F => f (t ^ 2))).symm
    _ = ∑ v : F, ∑ t ∈ univ.filter (fun t : F => t ^ 2 = v), f v := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_filter] at ht
        rw [ht.2]
    _ = ∑ v : F, (etaC F v + 1) * f v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard v]

/-! ## `q ≡ 1 (mod 4)`：四次特征与 Jacobi 和 -/

theorem Sq_sq_le_of_mod_four_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 1) :
    Sq F ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  classical
  have hcard5 : 5 ≤ Fintype.card F := by
    have h2 := Fintype.one_lt_card (α := F)
    omega
  have hdvd : 4 ∣ Fintype.card F - 1 := by
    have h : Fintype.card F = 4 * (Fintype.card F / 4) + 1 := by
      have := Nat.div_add_mod (Fintype.card F) 4
      omega
    exact ⟨Fintype.card F / 4, by omega⟩
  -- 单位群的生成元
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpow : ∀ (χ : MulChar F ℂ) (k : ℕ),
      χ (((g : Fˣ) : F) ^ k) = χ ((g : Fˣ) : F) ^ k := by
    intro χ k
    rw [← Units.val_pow_eq_pow_val g k, ← MulChar.coe_toUnitHom χ (g ^ k), map_pow,
      Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]
  have hval : ∀ (χ : MulChar F ℂ) (u : Fˣ) (n : ℕ), g ^ n = u →
      χ (u : F) = χ (g : F) ^ n := by
    intro χ u n hn
    subst hn
    rw [Units.val_pow_eq_pow_val]
    exact hpow χ n
  have hgen : ∀ u : Fˣ, ∃ n : ℕ, g ^ n = u := fun u =>
    (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr (hg u))
  -- 四次特征 ψ：把 g 送到 i
  have hζmem : Units.mk0 Complex.I (by simp) ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_mk0, Fintype.card_units]
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, I_pow_four, one_pow]
  set ψ : MulChar F ℂ := MulChar.ofRootOfUnity hζmem hg with hψdef
  have hψg : ψ (g : F) = Complex.I := by
    rw [hψdef]
    simpa using MulChar.ofRootOfUnity_spec hζmem hg
  -- g 不是平方，故 η(g) = -1
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgnsq : ¬ IsSquare (g : F) := by
    rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb
    have h2m : 2 * (Fintype.card F / 2) = Fintype.card F - 1 :=
      Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hF)
    have h1 : g ^ (Fintype.card F / 2) = 1 := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      calc ((g : Fˣ) : F) ^ (Fintype.card F / 2)
          = (b * b) ^ (Fintype.card F / 2) := by rw [hb]
        _ = b ^ (2 * (Fintype.card F / 2)) := by
            rw [mul_pow, ← pow_add, ← two_mul]
        _ = b ^ (Fintype.card F - 1) := by rw [h2m]
        _ = 1 := FiniteField.pow_card_sub_one_eq_one b hb0
    have h2 : orderOf g ∣ Fintype.card F / 2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2
    have hpos : 0 < Fintype.card F / 2 := by
      apply Nat.div_pos
      · omega
      · norm_num
    have hlt : Fintype.card F / 2 < Fintype.card F - 1 := by omega
    have := Nat.le_of_dvd hpos h2
    omega
  have hηg : etaC F (g : F) = -1 := by
    rw [etaC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hgnsq]
    norm_num
  -- ψ² = η
  have hψ2 : ψ ^ 2 = etaC F := by
    refine MulChar.ext (fun u => ?_)
    obtain ⟨n, hn⟩ := hgen u
    rw [MulChar.pow_apply_coe, hval ψ u n hn, hval (etaC F) u n hn, hψg, hηg]
    exact (neg_one_pow_eq_I_sq n).symm
  have hψ2_apply : ∀ t : F, etaC F t = ψ t ^ 2 := by
    intro t
    rw [← hψ2, MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0)]
  have hψne : ψ ≠ 1 := by
    intro h
    have h1 : ψ (g : F) = 1 := by rw [h]; exact MulChar.one_apply g.isUnit
    rw [hψg] at h1
    have := congrArg Complex.im h1
    simp at this
  have hηne : etaC F ≠ 1 := by
    intro h
    have h1 : etaC F (g : F) = 1 := by rw [h]; exact MulChar.one_apply g.isUnit
    rw [hηg] at h1
    norm_num at h1
  have hψηne : ψ * etaC F ≠ 1 := by
    intro h
    have h1 : (ψ * etaC F) (g : F) = 1 := by rw [h]; exact MulChar.one_apply g.isUnit
    rw [MulChar.mul_apply, hψg, hηg] at h1
    have := congrArg Complex.im h1
    simp at this
  have hηinv : (etaC F)⁻¹ = etaC F := inv_eq_of_mul_eq_one_right etaC_mul_self
  -- ψ⁻¹ = ψ³
  have hψ4mul : ψ ^ 3 * ψ = 1 := by
    refine MulChar.ext (fun u => ?_)
    obtain ⟨n, hn⟩ := hgen u
    rw [MulChar.mul_apply, MulChar.pow_apply_coe, hval ψ u n hn, hψg,
      MulChar.one_apply u.isUnit, ← pow_succ, show 3 + 1 = 4 from rfl, I_pow_pow_four n]
  have hψinv : ψ⁻¹ = ψ ^ 3 := (eq_inv_of_mul_eq_one_left hψ4mul).symm
  have hψinv_apply : ∀ x : F, ψ⁻¹ x = ψ x ^ 3 := by
    intro x
    rw [hψinv, MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0)]
  -- 共轭关系
  have hconjψ : ∀ x : F, (starRingEnd ℂ) (ψ x) = ψ x ^ 3 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, MulChar.map_zero]
      simp
    · obtain ⟨n, hn⟩ := hgen (isUnit_iff_ne_zero.mpr hx).unit
      have hxu : ψ x = Complex.I ^ n := by
        rw [← IsUnit.unit_spec (isUnit_iff_ne_zero.mpr hx)]
        rw [hval ψ _ n hn, hψg]
      rw [hxu, map_pow]
      have hI : (starRingEnd ℂ) Complex.I = (-1) * Complex.I := by
        rw [Complex.conj_I]; ring
      rw [hI, mul_pow, neg_one_pow_eq_I_sq, ← pow_succ]
  have hconjη : ∀ x : F, (starRingEnd ℂ) (etaC F x) = etaC F x := by
    intro x
    rw [etaC_apply]
    exact map_intCast (starRingEnd ℂ) (quadraticChar F x)
  have hη1 : etaC F (-1) = 1 := by
    rw [etaC_apply, quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
    have h2 : ¬ (Fintype.card F % 2 = 0) := by omega
    simp [h2, h4]
  -- S_q 写成两个 Jacobi 和之和
  have hS : ((Sq F : ℤ) : ℂ) = jacobiSum ψ (etaC F) + jacobiSum ψ⁻¹ (etaC F) := by
    have h1 : ((Sq F : ℤ) : ℂ) = ∑ t : F, etaC F (t ^ 3 - t) := by
      unfold Sq
      push_cast
      exact Finset.sum_congr rfl fun t _ => (etaC_apply (t ^ 3 - t)).symm
    rw [h1]
    have hterm : ∀ t : F, etaC F (t ^ 3 - t) = ψ (t ^ 2) * etaC F (t ^ 2 - 1) := by
      intro t
      calc etaC F (t ^ 3 - t) = etaC F t * etaC F (t ^ 2 - 1) := by
            rw [show t ^ 3 - t = t * (t ^ 2 - 1) by ring, map_mul]
        _ = ψ t ^ 2 * etaC F (t ^ 2 - 1) := by rw [hψ2_apply t]
        _ = ψ (t ^ 2) * etaC F (t ^ 2 - 1) := by
            rw [show ψ (t ^ 2) = ψ t ^ 2 from by rw [sq, map_mul, sq]]
    rw [Finset.sum_congr rfl fun t _ => hterm t]
    rw [sum_comp_sq hF (fun v => ψ v * etaC F (v - 1))]
    have hsplit : ∀ v : F, (etaC F v + 1) * (ψ v * etaC F (v - 1))
        = ψ v * etaC F (v - 1) + ψ v * (etaC F v * etaC F (v - 1)) := by
      intro v; ring
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
    have hJ1 : (∑ v : F, ψ v * etaC F (v - 1)) = jacobiSum ψ (etaC F) := by
      rw [jacobiSum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show v - 1 = (-1) * (1 - v) by ring, map_mul, hη1, one_mul]
    have hJ2 : (∑ v : F, ψ v * (etaC F v * etaC F (v - 1))) = jacobiSum ψ⁻¹ (etaC F) := by
      rw [jacobiSum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show v - 1 = (-1) * (1 - v) by ring, map_mul, hη1, one_mul]
      have hψ3 : ψ v * etaC F v = ψ⁻¹ v := by
        rw [hψinv_apply v, hψ2_apply v]
        ring
      rw [← hψ3]
      ring
    rw [hJ1, hJ2]
  -- Jacobi 和的乘积与共轭
  obtain ⟨nF, hpF, hcF⟩ := FiniteField.card F (ringChar F)
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact fun h => hpF.ne_zero h.symm
  have huv : jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F) = (Fintype.card F : ℂ) := by
    have h := jacobiSum_mul_jacobiSum_inv (F := F) (F' := ℂ) hchar (χ := ψ) (φ := etaC F)
      hψne hηne hψηne
    rwa [hηinv] at h
  have hconj : (starRingEnd ℂ) (jacobiSum ψ (etaC F)) = jacobiSum ψ⁻¹ (etaC F) := by
    simp only [jacobiSum, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hconjψ x, hconjη (1 - x), hψinv_apply x]
  -- 范数计算
  have hnu : Complex.normSq (jacobiSum ψ (etaC F)) = (Fintype.card F : ℝ) := by
    have h1 : ((Complex.normSq (jacobiSum ψ (etaC F)) : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
      rw [← Complex.mul_conj, hconj]
      exact huv
    have h2 : ((Complex.normSq (jacobiSum ψ (etaC F)) : ℝ) : ℂ)
        = ((Fintype.card F : ℝ) : ℂ) := by
      rw [h1]; push_cast; ring
    exact Complex.ofReal_injective h2
  have hu2 : ‖jacobiSum ψ (etaC F) ^ 2‖ = (Fintype.card F : ℝ) := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, hnu]
  have hconjv : (starRingEnd ℂ) (jacobiSum ψ⁻¹ (etaC F)) = jacobiSum ψ (etaC F) := by
    rw [← hconj, Complex.conj_conj]
  have hnv : Complex.normSq (jacobiSum ψ⁻¹ (etaC F)) = (Fintype.card F : ℝ) := by
    have h1 : ((Complex.normSq (jacobiSum ψ⁻¹ (etaC F)) : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
      rw [← Complex.mul_conj, hconjv, mul_comm]
      exact huv
    have h2 : ((Complex.normSq (jacobiSum ψ⁻¹ (etaC F)) : ℝ) : ℂ)
        = ((Fintype.card F : ℝ) : ℂ) := by
      rw [h1]; push_cast; ring
    exact Complex.ofReal_injective h2
  have hv2 : ‖jacobiSum ψ⁻¹ (etaC F) ^ 2‖ = (Fintype.card F : ℝ) := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, hnv]
  have huv2 : ‖(2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))‖
      = 2 * (Fintype.card F : ℝ) := by
    rw [norm_mul, huv, Complex.norm_ofNat, Complex.norm_natCast]
  -- 收尾：实数不等式
  have hS2 : ((Sq F : ℤ) : ℂ) ^ 2
      = jacobiSum ψ (etaC F) ^ 2
        + (2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))
        + jacobiSum ψ⁻¹ (etaC F) ^ 2 := by
    rw [hS]; ring
  have hbound : ‖((Sq F : ℤ) : ℂ) ^ 2‖ ≤ 4 * (Fintype.card F : ℝ) := by
    have h1 : ‖((Sq F : ℤ) : ℂ) ^ 2‖
        ≤ ‖jacobiSum ψ (etaC F) ^ 2‖
          + ‖(2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))‖
          + ‖jacobiSum ψ⁻¹ (etaC F) ^ 2‖ := by
      rw [hS2]
      calc ‖jacobiSum ψ (etaC F) ^ 2
              + (2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))
              + jacobiSum ψ⁻¹ (etaC F) ^ 2‖
          ≤ ‖jacobiSum ψ (etaC F) ^ 2
              + (2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))‖
            + ‖jacobiSum ψ⁻¹ (etaC F) ^ 2‖ := norm_add_le _ _
        _ ≤ (‖jacobiSum ψ (etaC F) ^ 2‖
              + ‖(2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F))‖)
            + ‖jacobiSum ψ⁻¹ (etaC F) ^ 2‖ := by
            have := norm_add_le (jacobiSum ψ (etaC F) ^ 2)
              ((2 : ℂ) * (jacobiSum ψ (etaC F) * jacobiSum ψ⁻¹ (etaC F)))
            linarith
    rw [hu2, huv2, hv2] at h1
    linarith
  have hsq : ‖((Sq F : ℤ) : ℂ) ^ 2‖ = ((Sq F : ℝ)) ^ 2 := by
    rw [norm_pow, Complex.norm_intCast, sq_abs]
  rw [hsq] at hbound
  have hfin : ((Sq F : ℤ) : ℝ) ^ 2 ≤ ((4 * (Fintype.card F) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hfin

/-- 任意奇特征有限域上的平方根界：`S_q² ≤ 4q`。 -/
theorem Sq_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : Sq F ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
    have hlt : Fintype.card F % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hmod2 : (Fintype.card F % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
      exact hodd
    have hcases : Fintype.card F % 4 = 0 ∨ Fintype.card F % 4 = 1
        ∨ Fintype.card F % 4 = 2 ∨ Fintype.card F % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [h] at hmod2; norm_num at hmod2
    · left; exact h
    · rw [h] at hmod2; norm_num at hmod2
    · right; exact h
  rcases h4 with h4 | h4
  · exact Sq_sq_le_of_mod_four_one hF h4
  · rw [Sq_eq_zero_of_mod_four_three h4]
    simp
