import FormalDerivativeRiemann.FunctionFieldRHGen

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 一般超椭圆曲线的 Hasse–Weil 界（任意亏格、任意扩域）

`FunctionFieldRHGen` 给出 `L_D` 的零点在临界线上，等价地：逆根模长
`‖α_i‖ = √q`。本文件把它翻译成**点数的 Weil 界**——函数域 RH 的经典形式：

对任意奇特征有限域 `F`、首一平方自由奇次 `D`（`deg D = 2g+1`，`g ≥ 1`），
以及任意满足 `#K = q^r` 的有限扩域 `K/F`（`r ≥ 1`）：

`| #{(x,y) ∈ K² : y² = D(x)} − #K | ≤ 2g·√(#K)`（`hasseWeil_affine_gen`），
射影形式（唯一无穷远点）：`| #E(K) − (#K + 1) | ≤ 2g·√(#K)`
（`hasseWeil_projective_gen`）。

证明链：

* `Naff_aeval_sub_card_eq_BQ`（任意次模的点数桥）
  `N_aff(K) − #K = BQ (chiResC D) r`；
* Newton 恒等式 `Σ_i α_i^r = −B_r`（`sum_pow_roots`）；
* 逆向零点模长 `‖α_i‖ = √q`（`FunctionFieldRHGen.normSq_LPoly_root_general`
  的逆根形式 `norm_alphaFam_eq_sqrt_of_prod`）。

于是 `|B_r| ≤ Σ_i ‖α_i‖^r = 2g·q^{r/2}`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- **幂和界**：`‖B_r‖ ≤ 2g·(√q)^r`（`r ≥ 1`）。 -/
theorem norm_BQ_le_gen {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D)
    {r : ℕ} (hr : 1 ≤ r) :
    ‖BQ (chiResC D) r‖ ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card F) ^ r := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hod : Odd d := ⟨g, by omega⟩
  obtain ⟨m', hm'⟩ := exists_card_eq_prime_pow (F := F) (p := p)
  -- 逆根模长
  have hA : (Real.sqrt (Fintype.card F)) ^ (2 * g) ≤ ‖AQ (chiResC D) (d - 1)‖ := by
    rw [norm_AQ_leading_of_squarefree hp2 hD hd hdg hg hsf]
    rw [show Real.sqrt (Fintype.card F) ^ (2 * g) = (Fintype.card F : ℝ) ^ g from by
      rw [pow_mul, Real.sq_sqrt (by positivity)]]
  have hnorm := norm_alphaFam_eq_sqrt_of_prod hp2 hD hd hdg hg hm'
    (by rwa [norm_roots_prod_eq hd1]) 
  -- Newton：`B_r = −Σ α^r`
  have hB : ((RPoly D d).roots.map fun a => a ^ r).sum = -BQ (chiResC D) r := by
    have h := sum_pow_roots hp2 hD hd hod hd1 (r - 1)
    rwa [Nat.sub_add_cancel hr] at h
  have hB' : BQ (chiResC D) r = -((RPoly D d).roots.map fun a => a ^ r).sum := by
    rw [hB]; ring
  rw [hB', norm_neg, ← sum_alphaFam_pow D d r]
  calc ‖∑ i : Fin (RPoly D d).roots.toList.length, alphaFam D d i ^ r‖
      ≤ ∑ i : Fin (RPoly D d).roots.toList.length, ‖alphaFam D d i ^ r‖ := norm_sum_le _ _
    _ = ∑ _i : Fin (RPoly D d).roots.toList.length,
          Real.sqrt (Fintype.card F) ^ r := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_pow, hnorm i]
    _ = (RPoly D d).roots.toList.length * Real.sqrt (Fintype.card F) ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (2 * g : ℝ) * Real.sqrt (Fintype.card F) ^ r := by
        rw [Multiset.length_toList, card_roots_RPoly hd1, hdg]
        norm_num

/-- **Weil 界（仿射形式，任意亏格与扩域）**：
`|N_aff(K) − #K| ≤ 2g√(#K)`，其中 `N_aff(K)` 是 `y² = D(x)` 在 `K` 上的仿射点数。 -/
theorem hasseWeil_affine_gen {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {r : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card K = Fintype.card F ^ r) :
    |(((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ)
        - (Fintype.card K : ℝ))|
      ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card K : ℝ) := by
  classical
  have hkF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  have hB := Naff_aeval_sub_card_eq_BQ (k := F) (K := K) (f := D) r hr hkF hcard
  have hb := norm_BQ_le_gen hp2 hD hd hdg hg hsf hr
  have hsqrt : Real.sqrt (Fintype.card K : ℝ) = Real.sqrt (Fintype.card F) ^ r := by
    rw [hcard, Nat.cast_pow]
    exact sqrt_pow_nat (x := (Fintype.card F : ℝ)) (Nat.cast_nonneg _) r
  have heq : ((((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ)
        - (Fintype.card K : ℝ) : ℝ) : ℂ) = BQ (chiResC D) r := by
    have hcast : ((((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ)
          - (Fintype.card K : ℝ) : ℝ) : ℂ)
        = ((((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℤ)
          - (Fintype.card K : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact hB
  have hnorm : |(((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ)
        - (Fintype.card K : ℝ))| = ‖BQ (chiResC D) r‖ := by
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hsqrt]
  exact hb

/-- **Weil 界（射影形式，任意亏格与扩域）**：`deg D` 为奇数时
曲线 `y² = D(x)` 只有唯一无穷远点，故 `#E(K) = N_aff(K) + 1`，
`|#E(K) − (#K + 1)| ≤ 2g√(#K)`。 -/
theorem hasseWeil_projective_gen {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {r : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card K = Fintype.card F ^ r) :
    |(((univ.filter (fun pt : K × K => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ) + 1
        - ((Fintype.card K : ℝ) + 1))|
      ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card K : ℝ) := by
  have h := hasseWeil_affine_gen (K := K) hp2 hD hd hdg hg hsf hr hcard
  convert h using 2 <;> ring

/-- **Weil 界（基域形式）**：`K = F` 时 `|N_aff(F) − q| ≤ 2g√q`。 -/
theorem hasseWeil_affine_base {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D) :
    |(((univ.filter (fun pt : F × F => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ)
        - (Fintype.card F : ℝ))|
      ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have h := hasseWeil_affine_gen (K := F) hp2 hD hd hdg hg hsf (r := 1)
    (by norm_num) (by rw [pow_one])
  simpa using h

/-- **Weil 界（基域，经典形式）**：`|#E(F) − (q+1)| ≤ 2g√q`。 -/
theorem hasseWeil_projective_base {D : F[X]} {d g : ℕ} (hp2 : p ≠ 2) (hD : D.Monic)
    (hd : D.natDegree = d) (hdg : d = 2 * g + 1) (hg : 1 ≤ g) (hsf : Squarefree D) :
    |(((univ.filter (fun pt : F × F => pt.2 ^ 2 = aeval pt.1 D)).card : ℝ) + 1
        - ((Fintype.card F : ℝ) + 1))|
      ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  have h := hasseWeil_affine_base hp2 hD hd hdg hg hsf
  convert h using 2 <;> ring

end FormalDerivativeRiemann
