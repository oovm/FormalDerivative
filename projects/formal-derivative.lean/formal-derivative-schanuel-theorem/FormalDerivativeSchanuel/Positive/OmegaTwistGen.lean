import FormalDerivativeSchanuel.Positive.OmegaHalfGen
import FormalDerivativeSchanuel.Positive.OmegaEvalGen

/-!
# 一般 `q` 的 Frobenius 扭转（25 号 · 卡点 (i)）

在 `KQ = F((u^{1/q}))` 上完成 `Ω` 的 Frobenius 扭转：

* 正向 Frobenius `frobK : k∞ →+* k∞`（`u ↦ u^q`，系数不动）及其系数公式；
* 有限层恒等式 `(1 − t·u^q)·frobK(Ω_N)(t) = Ω_{N+1}(t)`；
* 取系数极限得 `frobK(a_{k+1}) − u^q·frobK(a_k) = a_{k+1}`（`a_j = omegaCoeffG j`）；
* 由 `frobQ = embedQ ∘ frobK ∘ embedQ⁻¹` 得 `KQ` 中的系数扭转
  `frobInvQ(embedQ a_{k+1}) = embedQ a_{k+1} − embedQ u · embedQ a_k`。

这是 `q = 2` 版 `omegaCoeff_twist_coeff` 与 `frobInv_embedHalf_omegaCoeff` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-! ## 正向 Frobenius `u ↦ u^q` -/

/-- 指数乘以 `q`（加性）。 -/
def mulIntHom (F : Type*) [Fintype F] : ℤ →+ ℤ where
  toFun n := (Fintype.card F : ℤ) * n
  map_zero' := by simp
  map_add' x y := by ring

theorem mulIntHom_injective : Function.Injective (mulIntHom F) := by
  intro x y h
  simp only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := by positivity
  exact mul_left_cancel₀ (ne_of_gt hq) h

theorem mulIntHom_le_iff (g g' : ℤ) : mulIntHom F g ≤ mulIntHom F g' ↔ g ≤ g' := by
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := by positivity
  simp only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> nlinarith

/-- 指数嵌入 `ℤ ↪o ℤ`，`n ↦ q·n`。 -/
noncomputable def mulIntEmb (F : Type*) [Field F] [Fintype F] : ℤ ↪o ℤ :=
  OrderEmbedding.ofMapLEIff (mulIntHom F) (fun g g' => mulIntHom_le_iff F g g')

/-- **正向 Frobenius**：`u ↦ u^q`（系数在 `F_q` 中不动）。 -/
noncomputable def frobK : LaurentSeries F →+* LaurentSeries F where
  toFun := HahnSeries.embDomain (mulIntEmb F)
  map_one' := HahnSeries.embDomain_one _ (map_zero (mulIntHom F))
  map_mul' := HahnSeries.embDomain_mul _ (map_add (mulIntHom F))
  map_zero' := HahnSeries.embDomain_zero
  map_add' := HahnSeries.embDomain_add _

theorem frobK_apply (x : LaurentSeries F) :
    frobK F x = HahnSeries.embDomain (mulIntEmb F) x := rfl

/-- `frobK` 在像点处的系数。 -/
theorem frobK_coeff_apply (x : LaurentSeries F) (m : ℤ) :
    (frobK F x).coeff (mulIntHom F m) = x.coeff m := by
  rw [frobK_apply]
  exact HahnSeries.embDomain_coeff

/-- `frobK` 在非像点处系数为零。 -/
theorem frobK_coeff_eq_zero_of_notMem {x : LaurentSeries F} {n : ℤ}
    (hn : n ∉ Set.range (mulIntHom F)) : (frobK F x).coeff n = 0 := by
  rw [frobK_apply]
  exact HahnSeries.embDomain_of_notMem_range hn

/-- `frobK (u^n) = u^{q·n}`。 -/
theorem frobK_uG_pow (n : ℕ) :
    frobK F ((uG F) ^ n) = (uG F) ^ (Fintype.card F * n) := by
  rw [uG_pow F n]
  rw [show (frobK F (HahnSeries.single (n : ℤ) (1 : F)))
      = HahnSeries.single (mulIntHom F (n : ℤ)) (1 : F) by
    rw [frobK_apply]
    exact HahnSeries.embDomain_single]
  rw [uG_pow F (Fintype.card F * n)]
  congr 1

/-- `u^m` 乘法的系数平移。 -/
theorem coeff_uG_pow_mul (x : LaurentSeries F) (m : ℕ) (e : ℤ) :
    ((uG F) ^ m * x).coeff e = x.coeff (e - (m : ℤ)) := by
  rw [uG_pow F m, HahnSeries.coeff_single_mul]
  simp

/-! ## 有限层恒等式 -/

/-- 递推：`Ω_{N+1} = Ω_N·(1 − t·u^{q^{N+1}})`。 -/
theorem omegaPolyG_succ (N : ℕ) :
    omegaPolyG F (N + 1)
      = omegaPolyG F N
        * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 1)))
          * Polynomial.X) := by
  rw [omegaPolyG, Finset.prod_range_succ, ← omegaPolyG]

/-- **有限层扭转**：`(1 − t·u^q)·frobK(Ω_N)(t) = Ω_{N+1}(t)`。 -/
theorem one_sub_C_uG_pow_mul_map_frobK (N : ℕ) :
    (1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X)
      * (omegaPolyG F N).map (frobK F) = omegaPolyG F (N + 1) := by
  induction N with
  | zero =>
      have h : omegaPolyG F 0 = 1 := by rw [omegaPolyG, Finset.range_zero, Finset.prod_empty]
      have h1 : omegaPolyG F 1
          = 1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X := by
        rw [omegaPolyG, Finset.range_one, Finset.prod_singleton, pow_one]
      rw [h, h1, Polynomial.map_one, mul_one]
  | succ N ih =>
      rw [omegaPolyG_succ F (N + 1)]
      have hmap : (omegaPolyG F (N + 1)).map (frobK F)
          = (omegaPolyG F N).map (frobK F)
            * (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (N + 2))) * Polynomial.X) := by
        rw [omegaPolyG_succ F N, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          frobK_uG_pow F (Fintype.card F ^ (N + 1))]
        congr 2
        rw [show Fintype.card F * Fintype.card F ^ (N + 1) = Fintype.card F ^ (N + 2) from by
          rw [show N + 2 = (N + 1) + 1 from by omega, pow_succ]; ring]
      rw [hmap, ← mul_assoc, ih]

/-- **有限层系数扭转**（自然数次项）：
`frobK(a_{k+1,N}) − u^q·frobK(a_{k,N}) = a_{k+1,N+1}`。 -/
theorem coeff_twist_G (N k : ℕ) :
    frobK F ((omegaPolyG F N).coeff (k + 1))
        - (uG F) ^ Fintype.card F * frobK F ((omegaPolyG F N).coeff k)
      = (omegaPolyG F (N + 1)).coeff (k + 1) := by
  have h := one_sub_C_uG_pow_mul_map_frobK F N
  have h' : (1 - Polynomial.C ((uG F) ^ Fintype.card F) * Polynomial.X)
        * (omegaPolyG F N).map (frobK F)
      = (omegaPolyG F N).map (frobK F)
        - Polynomial.C ((uG F) ^ Fintype.card F)
          * (Polynomial.X * (omegaPolyG F N).map (frobK F)) := by ring
  rw [h'] at h
  have hc := congrArg (fun q : Polynomial (LaurentSeries F) => q.coeff (k + 1)) h
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_map, Polynomial.coeff_map] at hc
  exact hc

/-! ## 系数收敛：从 `k∞` 极限取系数 -/

/-- **系数最终稳定**：若 `f N → a`，则固定系数 `e` 最终等于 `a` 的系数。 -/
theorem eventually_coeff_eq_of_tendsto {f : ℕ → LaurentSeries F} {a : LaurentSeries F}
    (h : Tendsto f atTop (𝓝 a)) (e : ℤ) :
    ∀ᶠ N in atTop, (f N).coeff e = a.coeff e := by
  have hsub : Tendsto (fun N => f N - a) atTop (𝓝 0) := by
    have h' := h.sub (tendsto_const_nhds (x := a))
    simpa using h'
  have hv : Tendsto (fun N => Valued.v (f N - a)) atTop (𝓝 0) := by
    have h' := (continuous_valuationG F).tendsto (0 : LaurentSeries F) |>.comp hsub
    rw [map_zero] at h'
    simpa only [Function.comp_def] using h'
  have hnb : {y : WithZero (Multiplicative ℤ) |
      y < WithZero.exp (-(e + 1 : ℤ) + 1)} ∈ 𝓝 0 := by
    refine (WithZeroTopology.hasBasis_nhds_zero
      (Γ₀ := WithZero (Multiplicative ℤ))).mem_iff.mpr
      ⟨WithZero.exp (-(e + 1 : ℤ) + 1), WithZero.exp_ne_zero, ?_⟩
    exact fun y hy => hy
  filter_upwards [hv hnb] with N hN
  change Valued.v (f N - a) < WithZero.exp (-(e + 1 : ℤ) + 1) at hN
  have hle : Valued.v (f N - a) ≤ WithZero.exp (-(e + 1 : ℤ)) := by
    rcases eq_or_ne (Valued.v (f N - a)) 0 with h0 | h0
    · rw [h0]
      exact zero_le
    · obtain ⟨k, hk⟩ : ∃ k : ℤ,
          Valued.v (f N - a) = (WithZero.exp k : WithZero (Multiplicative ℤ)) :=
        ⟨WithZero.log (Valued.v (f N - a)), (WithZero.exp_log h0).symm⟩
      rw [hk] at hN ⊢
      rw [WithZero.exp_lt_exp] at hN
      rw [WithZero.exp_le_exp]
      omega
  have hc : (f N - a).coeff e = 0 :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := F)).mp hle e (by omega)
  have hc' : (f N).coeff e - a.coeff e = 0 := by
    simpa only [HahnSeries.coeff_sub] using hc
  exact sub_eq_zero.mp hc'

/-! ## 非负支撑 -/

/-- 非负支撑：负指数处系数为零。 -/
def HasNonnegSupport (F : Type*) [Field F] (x : LaurentSeries F) : Prop :=
  ∀ n : ℤ, n < 0 → x.coeff n = 0

theorem hasNonnegSupport_zero : HasNonnegSupport F (0 : LaurentSeries F) := by
  intro n _
  simp

theorem hasNonnegSupport_one : HasNonnegSupport F (1 : LaurentSeries F) := by
  intro n hn
  show (HahnSeries.single (0 : ℤ) (1 : F)).coeff n = 0
  exact HahnSeries.coeff_single_of_ne (by omega)

theorem HasNonnegSupport.add {x y : LaurentSeries F}
    (hx : HasNonnegSupport F x) (hy : HasNonnegSupport F y) :
    HasNonnegSupport F (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem HasNonnegSupport.neg {x : LaurentSeries F} (hx : HasNonnegSupport F x) :
    HasNonnegSupport F (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, hx n hn, neg_zero]

theorem HasNonnegSupport.sub {x y : LaurentSeries F}
    (hx : HasNonnegSupport F x) (hy : HasNonnegSupport F y) :
    HasNonnegSupport F (x - y) := by
  rw [sub_eq_add_neg]
  exact HasNonnegSupport.add F hx (HasNonnegSupport.neg F hy)

theorem HasNonnegSupport.mul {x y : LaurentSeries F}
    (hx : HasNonnegSupport F x) (hy : HasNonnegSupport F y) :
    HasNonnegSupport F (x * y) := by
  intro n hn
  by_contra hne
  have hmem : n ∈ (x * y).support := (HahnSeries.mem_support _ _).mpr hne
  have hsub := HahnSeries.support_mul_subset (x := x) (y := y) hmem
  rw [Set.mem_add] at hsub
  obtain ⟨i, hi, j, hj, hij⟩ := hsub
  rcases lt_or_ge i 0 with hi0 | hi0
  · exact (HahnSeries.mem_support x i).mp hi (hx i hi0)
  · have hj0 : j < 0 := by omega
    exact (HahnSeries.mem_support y j).mp hj (hy j hj0)

theorem hasNonnegSupport_finset_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentSeries F)
    (h : ∀ i ∈ s, HasNonnegSupport F (g i)) :
    HasNonnegSupport F (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNonnegSupport_zero (F := F)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact HasNonnegSupport.add F (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- `u^m` 具有非负支撑。 -/
theorem hasNonnegSupport_uG_pow (m : ℕ) : HasNonnegSupport F ((uG F) ^ m) := by
  intro n hn
  rw [uG_pow F m]
  exact HahnSeries.coeff_single_of_ne (by omega)

/-- `Ω_N` 的每个系数具有非负支撑（用系数递推归纳）。 -/
theorem hasNonnegSupport_omegaPolyG_coeff (N : ℕ) (j : ℕ) :
    HasNonnegSupport F ((omegaPolyG F N).coeff j) := by
  induction N generalizing j with
  | zero =>
      have h : omegaPolyG F 0 = 1 := by rw [omegaPolyG, Finset.range_zero, Finset.prod_empty]
      rw [h]
      rcases j with _ | _ | j
      · simpa using hasNonnegSupport_one F
      · rw [show (1 : Polynomial (LaurentSeries F)).coeff 1
            = (0 : LaurentSeries F) from by rw [Polynomial.coeff_one]; norm_num]
        exact hasNonnegSupport_zero F
      · rw [show (1 : Polynomial (LaurentSeries F)).coeff (j + 2)
            = (0 : LaurentSeries F) from by rw [Polynomial.coeff_one]; simp]
        exact hasNonnegSupport_zero F
  | succ N ih =>
      rcases j with _ | k
      · have h : (omegaPolyG F (N + 1)).coeff 0 = (omegaPolyG F N).coeff 0 := by
          rw [omegaPolyG_succ F N, Polynomial.coeff_mul]
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X]
        rw [h]
        exact ih 0
      · rw [coeff_omegaPolyG_succ_succ F N k]
        exact HasNonnegSupport.sub F (ih (k + 1))
          (HasNonnegSupport.mul F (ih k) (hasNonnegSupport_uG_pow F _))

/-- `omegaCoeffG` 的负指数系数为零。 -/
theorem omegaCoeffG_coeff_eq_zero_of_neg (j : ℕ) {n : ℤ} (hn : n < 0) :
    (omegaCoeffG F j).coeff n = 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_coeff_eq_of_tendsto F (tendsto_omegaCoeffG F j) n)
  rw [← hN N le_rfl]
  exact hasNonnegSupport_omegaPolyG_coeff F N j n hn

/-! ## 扭转恒等式 -/

/-- `frobK` 系数的最终稳定性。 -/
theorem eventually_frobK_coeff_eq (j : ℕ) (n : ℤ) :
    ∀ᶠ N in atTop, (frobK F ((omegaPolyG F N).coeff j)).coeff n
      = (frobK F (omegaCoeffG F j)).coeff n := by
  by_cases hn : n ∈ Set.range (mulIntHom F)
  · obtain ⟨m, hm⟩ := hn
    rw [← hm]
    simp only [frobK_coeff_apply]
    exact eventually_coeff_eq_of_tendsto F (tendsto_omegaCoeffG F j) m
  · have h0 : ∀ N, (frobK F ((omegaPolyG F N).coeff j)).coeff n = 0 :=
      fun N => frobK_coeff_eq_zero_of_notMem F hn
    have h1 : (frobK F (omegaCoeffG F j)).coeff n = 0 :=
      frobK_coeff_eq_zero_of_notMem F hn
    rw [h1]
    filter_upwards with N
    exact h0 N

/-- 有限层扭转的整数系数形式。 -/
theorem coeff_twist_G_int (N k : ℕ) (n : ℤ) :
    (frobK F ((omegaPolyG F N).coeff (k + 1))).coeff n
        - ((uG F) ^ Fintype.card F * frobK F ((omegaPolyG F N).coeff k)).coeff n
      = ((omegaPolyG F (N + 1)).coeff (k + 1)).coeff n := by
  have h := congrArg (fun x : LaurentSeries F => x.coeff n) (coeff_twist_G F N k)
  rwa [HahnSeries.coeff_sub] at h

/-- **系数扭转恒等式（`k∞`）**：
`frobK(a_{k+1}) − u^q·frobK(a_k) = a_{k+1}`。 -/
theorem frobK_omegaCoeffG_twist (k : ℕ) :
    frobK F (omegaCoeffG F (k + 1))
        - (uG F) ^ Fintype.card F * frobK F (omegaCoeffG F k)
      = omegaCoeffG F (k + 1) := by
  ext n
  have hL : ∀ᶠ N in atTop,
      (frobK F ((omegaPolyG F N).coeff (k + 1))).coeff n
        - ((uG F) ^ Fintype.card F * frobK F ((omegaPolyG F N).coeff k)).coeff n
      = (frobK F (omegaCoeffG F (k + 1))).coeff n
        - ((uG F) ^ Fintype.card F * frobK F (omegaCoeffG F k)).coeff n := by
    filter_upwards [eventually_frobK_coeff_eq F (k + 1) n,
      eventually_frobK_coeff_eq F k (n - (Fintype.card F : ℤ))] with N h1 h2
    rw [h1, coeff_uG_pow_mul F _ (Fintype.card F) n,
      coeff_uG_pow_mul F _ (Fintype.card F) n, h2]
  have hR : ∀ᶠ N in atTop,
      ((omegaPolyG F (N + 1)).coeff (k + 1)).coeff n
        = (omegaCoeffG F (k + 1)).coeff n :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_coeff_eq_of_tendsto F (tendsto_omegaCoeffG F (k + 1)) n)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL.and hR)
  obtain ⟨hLN, hRN⟩ := hN N le_rfl
  have hEq : (frobK F (omegaCoeffG F (k + 1))).coeff n
        - ((uG F) ^ Fintype.card F * frobK F (omegaCoeffG F k)).coeff n
      = (omegaCoeffG F (k + 1)).coeff n :=
    hLN.symm.trans ((coeff_twist_G_int F N k n).trans hRN)
  rw [HahnSeries.coeff_sub]
  exact hEq

/-- **`embedQ` 与 `frobK` 交换**：`embedQ ∘ frobK = frobQ ∘ embedQ`。 -/
theorem embedQ_frobK (x : LaurentSeries F) :
    embedQ F (frobK F x) = frobQ F (embedQ F x) := by
  ext γ
  by_cases hγ : γ ∈ Set.range (intToRatHomG)
  · obtain ⟨n, hn⟩ := hγ
    rw [← hn, embedQ_coeff, frobQ_coeff]
    by_cases hdiv : n ∈ Set.range (mulIntHom F)
    · obtain ⟨m, hm⟩ := hdiv
      rw [← hm]
      simp only [frobK_coeff_apply]
      have harg : intToRatHomG (mulIntHom F m) / (Fintype.card F : ℚ) = intToRatHomG m := by
        simp only [intToRatHomG, mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        push_cast
        field_simp
      rw [harg]
      exact (embedQ_coeff F x m).symm
    · rw [frobK_coeff_eq_zero_of_notMem F hdiv, embedQ_coeff_eq_zero_of_notMem F]
      rintro ⟨m, hm⟩
      simp only [intToRatHomG, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hm
      apply hdiv
      refine ⟨m, ?_⟩
      have hq : ((Fintype.card F : ℚ)) ≠ 0 := cardCastQ_ne_zero F
      have hcast : (n : ℚ) = (m : ℚ) * (Fintype.card F : ℚ) := by
        field_simp at hm ⊢
        linarith
      have hz : m * (Fintype.card F : ℤ) = n := by
        exact_mod_cast hcast.symm
      simpa only [mulIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_comm] using hz
  · rw [embedQ_coeff_eq_zero_of_notMem F hγ, frobQ_coeff,
      embedQ_coeff_eq_zero_of_notMem F]
    rintro ⟨m, hm⟩
    simp only [intToRatHomG, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hm
    apply hγ
    refine ⟨(Fintype.card F : ℤ) * m, ?_⟩
    simp only [intToRatHomG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hq : ((Fintype.card F : ℚ)) ≠ 0 := cardCastQ_ne_zero F
    push_cast
    rw [hm]
    field_simp

/-- **`KQ` 中的系数扭转**：
`frobInvQ(embedQ a_{k+1}) = embedQ a_{k+1} − embedQ u · embedQ a_k`。 -/
theorem frobInvQ_embedQ_omegaCoeffG (k : ℕ) :
    frobInvQ F (embedQ F (omegaCoeffG F (k + 1)))
      = embedQ F (omegaCoeffG F (k + 1))
        - embedQ F (uG F) * embedQ F (omegaCoeffG F k) := by
  apply frobQ_injective
  rw [frobQ_frobInvQ, map_sub, map_mul]
  have ht := congrArg (embedQ F) (frobK_omegaCoeffG_twist F k)
  rw [map_sub, map_mul, embedQ_frobK F, embedQ_frobK F,
    show embedQ F ((uG F) ^ Fintype.card F) = frobQ F (embedQ F (uG F)) from by
      have h1 : (uG F) ^ Fintype.card F = frobK F ((uG F) ^ 1) := by
        rw [frobK_uG_pow F 1, Nat.mul_one]
      rw [h1, embedQ_frobK F, pow_one]] at ht
  exact ht.symm

end OmegaGen
end Positive
end FormalDerivativeSchanuel
