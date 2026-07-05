import FormalDerivativeRiemann.KummerGeneralRootBound
import FormalDerivativeRiemann.KummerSplitLeadGen
import FormalDerivativeRiemann.KummerThreePointGeneral

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般互素次数的首项系数模长（逻辑块 S92）

对分裂的互异线性因子模型，超平面 Fourier 求和的末端特征是 `χ⁻ᵈ`，
而不是三次同余情形的 `χ⁻¹`。当 `χ ≠ 1` 且 `χᵈ ≠ 1` 时，
`χ⁻ᵈ ≠ 1`，末端 Gauss 和同样具有模长 `√q`。

本块先证明一般 Fourier 求值公式，再接到 `AQ_split_eq_gen`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **一般次数超平面的 Gauss 和求值**：`χ ≠ 1`、`χᵈ ≠ 1`、`c_i ≠ 0` 时
`Σ_s ψ(−s)∏_i Σ_x χ(x)ψ(sc_ix)
  = χ⁻¹(∏c)·χ⁻ᵈ(−1)·G(χ)^d·G(χ⁻ᵈ)`。 -/
theorem sum_psi_gauss_prod_coprime_gen {ψ : AddChar k ℂ} (χ : MulChar k ℂ)
    (hχ1 : χ ≠ 1) {d : ℕ} (hχd_ne : χ ^ d ≠ 1)
    {c : Fin d → k} (hc : ∀ i, c i ≠ 0) :
    (∑ s : k, ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x))
      = χ⁻¹ (∏ i, c i) * (χ ^ d)⁻¹ (-1)
        * (gaussSum χ ψ) ^ d * gaussSum (χ ^ d)⁻¹ ψ := by
  classical
  have hd0 : d ≠ 0 := by
    intro hd
    exact hχd_ne (by rw [hd, pow_zero])
  have hz : ∀ s : k, s = 0 → ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
    intro s hs
    have hzero : ∏ i, ∑ x : k, χ x * ψ (s * c i * x) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd0⟩) ?_
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    rw [hzero, mul_zero]
  have hterm : ∀ s : k, s ≠ 0 →
      ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)
        = (χ⁻¹ (∏ i, c i) * (gaussSum χ ψ) ^ d)
            * (ψ (-s) * (χ ^ d)⁻¹ s) := by
    intro s hs
    have hfac : ∀ i : Fin d, (∑ x : k, χ x * ψ (s * c i * x))
        = (χ (s * c i))⁻¹ * gaussSum χ ψ :=
      fun i => sum_mul_psi_eq_inv_mul_gaussSum χ hs (hc i)
    have hprod : (∏ i, ∑ x : k, χ x * ψ (s * c i * x))
        = (∏ i : Fin d, (χ (s * c i))⁻¹) * (gaussSum χ ψ) ^ d := by
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcprod : (∏ i : Fin d, c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
    have hprod2 : (∏ i : Fin d, (χ (s * c i))⁻¹)
        = χ⁻¹ (∏ i, c i) * (χ ^ d)⁻¹ s := by
      rw [Finset.prod_inv_distrib, ← mulChar_prod]
      have harg : (∏ i : Fin d, (s * c i)) = s ^ d * ∏ i, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [harg, map_mul, map_pow, mul_inv_rev,
        ← mulChar_inv_apply_eq_inv χ hcprod]
      have hinv : (χ ^ d)⁻¹ s = (χ s ^ d)⁻¹ := by
        rw [mulChar_inv_apply_eq_inv (χ ^ d) hs, MulChar.pow_apply' χ hd0 s]
      rw [hinv]
    rw [hprod, hprod2]
    ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset k))
    (f := fun s => ψ (-s) * ∏ i, ∑ x : k, χ x * ψ (s * c i * x)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl (fun s hs => hterm s (Finset.mem_erase.mp hs).1)]
  rw [← Finset.mul_sum, sum_psi_neg_mul_char (χ ^ d)⁻¹]
  ring

/-- `χᵈ ≠ 1` 时 `χ⁻ᵈ ≠ 1`。 -/
theorem inv_pow_ne_one_of_pow_ne_one {χ : MulChar k ℂ} {d : ℕ}
    (hχd : χ ^ d ≠ 1) : (χ ^ d)⁻¹ ≠ 1 := by
  intro h
  apply hχd
  have h2 := congrArg Inv.inv h
  rwa [inv_inv, inv_one] at h2

/-- **一般互素阶分裂模型的首项系数模长**。 -/
theorem norm_AQ_leading_split_coprime {φ : MulChar kˣ ℂ} {m d : ℕ}
    (hφm : φ ^ m = 1) (hφ1 : φ ≠ 1) (hco : Nat.Coprime m d)
    (hd1 : 1 ≤ d) {a : Fin d → k} (ha : Function.Injective a) :
    ‖AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
  classical
  set χ : MulChar k ℂ := kummerChar φ with hχ
  have hχ1 : χ ≠ 1 := kummerChar_ne_one hφ1
  have hφd : φ ^ d ≠ 1 := pow_ne_one_of_coprime φ hφ1 hφm hco
  have hχd : χ ^ d ≠ 1 := by
    intro h
    apply hφd
    apply MulChar.ext'
    intro c
    have hc := DFunLike.congr_fun h (c : k)
    have hd0 : d ≠ 0 := by omega
    rw [MulChar.pow_apply' χ hd0 (c : k), kummerChar_apply_unit,
      MulChar.one_apply (show IsUnit (c : k) from isUnit_iff_ne_zero.mpr (Units.ne_zero c))] at hc
    rw [MulChar.pow_apply' φ hd0 c]
    simpa only [MulChar.one_apply (Group.isUnit c)] using hc
  have hχinv1 : (χ ^ d)⁻¹ ≠ 1 := inv_pow_ne_one_of_pow_ne_one hχd
  have hc : ∀ i : Fin d, lagWeight a i ≠ 0 := by
    intro i
    rw [lagWeight]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero_of_ne fun h' => hji (ha h').symm
  have hcprod : (∏ i : Fin d, lagWeight a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  obtain ⟨ψ, hψ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  rw [AQ_split_eq_gen hd1 ha,
    sum_hyperplane_prod_mulChar χ ψ hψ (fun i => lagWeight a i),
    sum_psi_gauss_prod_coprime_gen χ hχ1 hχd hc]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hA : ‖χ⁻¹ (∏ i, lagWeight a i)‖ = 1 :=
    PowerFiber.norm_apply_eq_one hcprod
  have hB : ‖(χ ^ d)⁻¹ (-1 : k)‖ = 1 :=
    PowerFiber.norm_apply_eq_one (by norm_num : (-1 : k) ≠ 0)
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum χ hχ1 ψ hψ
  have hG' : ‖gaussSum (χ ^ d)⁻¹ ψ‖ = Real.sqrt (Fintype.card k) :=
    norm_gaussSum (χ ^ d)⁻¹ hχinv1 ψ hψ
  have hq : ‖(1 / (Fintype.card k : ℂ))‖ = (Fintype.card k : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_natCast, one_div]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hq, hA, hB, hG, hG']
  simp only [one_mul, mul_one]
  exact inv_mul_pow_sqrt_mul_sqrt hqpos hd1

/-- **一般分裂 Kummer L 因子的零点模长**：在 S89–S91 的塔参数条件下，
`Lφ(u)=0` 蕴含 `‖u‖²=q⁻¹`。 -/
theorem LpolyGenR_root_normSq_split_coprime_of_BQ
    {m d g Ag s : ℕ} {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {t : ℕ} {a : Fin d → k}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ha : Function.Injective a)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (hk : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card k = p ^ (2 * s))
    {φ : Xm k m} (hφ1 : φ ≠ 1) {u : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  let D : k[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))
  have hDmonic : D.Monic := Polynomial.monic_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_sub_C (a i))
  have hD : D.natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd_eq : d = 1 := by omega
    rw [hd_eq, Nat.sub_self, mul_zero] at hg
    omega
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card k) :=
    norm_alphaFamK_le_sqrt_of_BQ_gen p hDmonic hD hd1 hco hm hg hg1 hAg
      hcop hL hs hk hgpow hcard hφ1
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hd1]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; exact Nat.sub_pos_of_lt hd2⟩⟩
  have hcardι : Fintype.card (Fin (RpolyK φ D d).roots.toList.length) = d - 1 := by
    rw [Fintype.card_fin, hlen]
  have hprod : ∏ i, ‖alphaFamK φ D d i‖
      = (Real.sqrt (Fintype.card k)) ^ Fintype.card
          (Fin (RpolyK φ D d).roots.toList.length) := by
    rw [prod_norm_alphaFamK, norm_roots_prod_K φ D hd1, hcardι,
      norm_AQ_leading_split_coprime (show φ.1 ^ m = 1 from by simpa [kummerSubgroup] using φ.2)
        hφ1val hco hd1 ha]
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  refine normSq_eq_inv_of_split_prod hqpos (alphaFamK φ D d) hup hprod ?_
  rw [← eval_eq_prod_alphaFamK φ D hd1 u]
  exact hu

/-- **一般分裂 Kummer L 因子的临界线**。 -/
theorem LpolyGenR_critical_line_split_coprime_of_BQ
    {m d g Ag s : ℕ} {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {t : ℕ} {a : Fin d → k}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ha : Function.Injective a)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (hk : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card k = p ^ (2 * s))
    {φ : Xm k m} (hφ1 : φ ≠ 1) {u z : ℂ}
    (hu : (LpolyGenR φ (∏ i, (Polynomial.X - Polynomial.C (a i))) d).eval u = 0)
    (hz : u = (Fintype.card k : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_split_coprime_of_BQ p ha hd1 hco hm hg hg1 hAg
      hcop hL hs hk hgpow hcard hφ1 hu) hz

/-- 一般 Kummer 曲线有理 ζ 函数的非平凡分子。 -/
noncomputable def generalKummerZetaFun (m d : ℕ) (D : k[X]) (u : ℂ) : ℂ :=
  (∏ φ ∈ sK (k := k) (m := m), (LpolyGenR φ D d).eval u)
    / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

/-- 非极点处的 ζ 零点等价于某个非平凡 L 因子为零。 -/
theorem generalKummerZetaFun_eq_zero_iff {m d : ℕ} {D : k[X]} {u : ℂ}
    (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    generalKummerZetaFun (k := k) m d D u = 0
      ↔ (∏ φ ∈ sK (k := k) (m := m), (LpolyGenR φ D d).eval u) = 0 := by
  unfold generalKummerZetaFun
  have hden : ((1 - u) * (1 - (Fintype.card k : ℂ) * u)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr ?_)
    intro h
    exact huq (by linear_combination -h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hden
  · exact Or.inl

/-- **一般分裂 Kummer 曲线的 ζ 零点模长**。 -/
theorem generalKummer_zeta_zero_RH_split
    {m d g Ag s t : ℕ} {a : Fin d → k}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ha : Function.Injective a)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (hk : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card k = p ^ (2 * s))
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := k) m d
      (∏ i, (Polynomial.X - Polynomial.C (a i))) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hprod := (generalKummerZetaFun_eq_zero_iff hu huq).mp hZ
  obtain ⟨φ, hφs, hφ0⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sK, Finset.mem_erase] at hφs
  obtain ⟨hne, -⟩ := hφs
  have hφ1 : φ ≠ 1 := by
    intro h
    apply hne
    exact Subtype.ext (congrArg Subtype.val h)
  exact LpolyGenR_root_normSq_split_coprime_of_BQ p ha hd1 hco hm hg hg1 hAg
    hcop hL hs hk hgpow hcard hφ1 hφ0

/-- **一般分裂 Kummer 曲线的 ζ 临界线**。 -/
theorem generalKummer_zeta_critical_line_split
    {m d g Ag s t : ℕ} {a : Fin d → k}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ha : Function.Injective a)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * t) (hk : 2 ≤ t)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card k = p ^ (2 * s))
    {u z : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := k) m d
      (∏ i, (Polynomial.X - Polynomial.C (a i))) u = 0)
    (hz : u = (Fintype.card k : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (generalKummer_zeta_zero_RH_split p ha hd1 hco hm hg hg1 hAg
      hcop hL hs hk hgpow hcard hu huq hZ) hz

/-- 分裂模型的指数级数 ζ 等于上述有理乘积的幂级数嵌入。 -/
theorem ZKserG_eq_ratio_split_coprime
    {m d : ℕ} {a : Fin d → k} (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) :
    ZKserG (k := k) (m := m) (∏ i, (Polynomial.X - Polynomial.C (a i)))
      = ZratGenR (k := k) (m := m)
          (∏ i, (Polynomial.X - Polynomial.C (a i))) d := by
  let D : k[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))
  have hDmonic : D.Monic := Polynomial.monic_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_sub_C (a i))
  have hD : D.natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  have hDpos : 0 < D.natDegree := by rw [hD]; exact hd1
  refine ZKserG_eq_ratio_gen D hDpos hd1 ?_
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  exact AQ_eq_zero_of_monic_of_coprime hφm hφ1 hco hDmonic hD hd1 hn

end Kummer
end FormalDerivativeRiemann
