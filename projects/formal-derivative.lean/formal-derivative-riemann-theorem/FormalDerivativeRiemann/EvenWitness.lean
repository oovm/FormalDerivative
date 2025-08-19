import FormalDerivativeRiemann.DegreeLTSum
import FormalDerivativeRiemann.EvenReduction
import FormalDerivativeRiemann.GeneralCubicChar

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模：见证元 `u` 给出 `T = 0`

设 `D ∈ F[X]` 首一、`deg D = d`（`d` 偶），`T := Σ_{deg r < d} η(res(r, D))`。

若存在与 `D` 互素的 `u`（`deg u < d`）满足 `η(res(u, D)) = −1`，则
`r ↦ u·r mod D` 是 `degreeLT F d` 上的双射，且
`χ(u r) = χ(u)·χ(r) = −χ(r)`，于是 `T = −T`，故 `T = 0`。

* `natDegree_lt_of_mem_degreeLT`：`degreeLT` 中元素的次数 `< d`；
* `sum_degreeLT_eq_zero_of_witness`：**见证元 ⇒ `T = 0`**。

于是 `T = 0`（从而 `A_n = 0`、`L(1) = 0`）归结为见证元的存在性：
`D` 的不可约因子 `P` 给出剩余域 `F[x]/(P)`，其中二次特征非平凡，
再经中国剩余拼出 `u ≡ v (mod P)`、`u ≡ 1 (mod D/P)`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `degreeLT` 中元素的次数 `< d`（`d > 0`）。 -/
theorem natDegree_lt_of_mem_degreeLT {m : ℕ} {f : F[X]} (hf : f ∈ Polynomial.degreeLT F m)
    (hm : 0 < m) : f.natDegree < m := by
  have h := Polynomial.mem_degreeLT.mp hf
  rcases eq_or_ne f 0 with h0 | h0
  · rw [h0, Polynomial.natDegree_zero]; exact hm
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr h

/-- **见证元 ⇒ `T = 0`**：`u` 与 `D` 互素、`deg u < d`、`η(res(u,D)) = −1`
⇒ `Σ_{deg r < d} η(res(r,D)) = 0`。 -/
theorem sum_degreeLT_eq_zero_of_witness {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hev : Even d) (hD : D.Monic) (hd : D.natDegree = d) (hd0 : 0 < d)
    {u : F[X]} (hudeg : u.natDegree < d) (hcop : IsCoprime u D)
    (hchi : etaQ (F := F) (Polynomial.resultant u D) = -1) :
    (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D)) = 0 := by
  classical
  have hD1 : D ≠ 1 := by
    rintro rfl
    rw [Polynomial.natDegree_one] at hd
    omega
  -- `r ↦ u·r mod D`
  set φ : Polynomial.degreeLT F d → Polynomial.degreeLT F d := fun r =>
    ⟨(u * r.1) %ₘ D, Polynomial.mem_degreeLT.mpr (by
      have hlt : ((u * r.1) %ₘ D).natDegree < d := by
        have h := Polynomial.natDegree_modByMonic_lt (u * r.1) hD hD1
        rwa [hd] at h
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt))⟩ with hφ
  -- 单射
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    have h1 : (u * r₁.1) %ₘ D = (u * r₂.1) %ₘ D := congrArg Subtype.val h
    have hdvd : D ∣ u * (r₁.1 - r₂.1) := by
      have h₁ := Polynomial.dvd_modByMonic_sub (u * r₁.1) D
      have h₂ := Polynomial.dvd_modByMonic_sub (u * r₂.1) D
      have hdiv := dvd_sub h₁ h₂
      have heq : (u * r₁.1 %ₘ D - u * r₁.1) - (u * r₂.1 %ₘ D - u * r₂.1)
          = -(u * r₁.1 - u * r₂.1) := by rw [h1]; ring
      rw [heq] at hdiv
      have hfin := dvd_neg.mp hdiv
      simpa [mul_sub] using hfin
    have hdvd' : D ∣ (r₁.1 - r₂.1) := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hdeg : (r₁.1 - r₂.1).natDegree < d :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le r₁.1 r₂.1)
        (max_lt (natDegree_lt_of_mem_degreeLT r₁.2 hd0)
          (natDegree_lt_of_mem_degreeLT r₂.2 hd0))
    have hzero : r₁.1 - r₂.1 = 0 := by
      rcases eq_or_ne (r₁.1 - r₂.1) 0 with h0 | h0
      · exact h0
      · have hle := Polynomial.natDegree_le_of_dvd hdvd' h0
        omega
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hbij : Function.Bijective φ :=
    ⟨hinj, (Finite.injective_iff_surjective).mp hinj⟩
  -- 逐项：`χ(φ r) = χ(u)·χ(r)`
  have hstep : ∀ r : Polynomial.degreeLT F d,
      etaQ (F := F) (Polynomial.resultant (φ r).1 D)
        = etaQ (F := F) (Polynomial.resultant u D)
          * etaQ (F := F) (Polynomial.resultant r.1 D) := by
    intro r
    have hrdeg : ((u * r.1) %ₘ D).natDegree < d := by
      have h := Polynomial.natDegree_modByMonic_lt (u * r.1) hD hD1
      rwa [hd] at h
    have hdiv : (u * r.1) %ₘ D + D * ((u * r.1) /ₘ D) = u * r.1 :=
      Polynomial.modByMonic_add_div _ D
    have hclass : etaQ (F := F) (Polynomial.resultant ((u * r.1) %ₘ D) D)
        = etaQ (F := F) (Polynomial.resultant (u * r.1) D) := by
      rw [show Polynomial.resultant (u * r.1) D
          = Polynomial.resultant ((u * r.1) %ₘ D) D from by
        conv_lhs => rw [← hdiv]
        exact resultant_add_mul_of_monic_even hev hD hd hrdeg]
    have hval : (φ r).1 = (u * r.1) %ₘ D := rfl
    rw [hval, hclass]
    have hmul := chiResC_mul (k := F) D u r.1 (by rw [hd]; exact hd0)
    simpa only [chiResC, chiRes, etaQ] using hmul
  -- 组装
  have h1 : (∑ r : Polynomial.degreeLT F d,
        etaQ (F := F) (Polynomial.resultant (φ r).1 D))
      = ∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant u D)
          * etaQ (F := F) (Polynomial.resultant r.1 D) :=
    Finset.sum_congr rfl (fun r _ => hstep r)
  have h2 : (∑ r : Polynomial.degreeLT F d,
        etaQ (F := F) (Polynomial.resultant (φ r).1 D))
      = ∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D) :=
    Fintype.sum_equiv (Equiv.ofBijective φ hbij)
      (fun r : Polynomial.degreeLT F d => etaQ (F := F) (Polynomial.resultant (φ r).1 D))
      (fun r : Polynomial.degreeLT F d => etaQ (F := F) (Polynomial.resultant r.1 D))
      (fun r => rfl)
  have hT : (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      = etaQ (F := F) (Polynomial.resultant u D)
        * ∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D) := by
    conv_lhs => rw [← h2]
    rw [h1, Finset.mul_sum]
  rw [hchi] at hT
  have hzero : (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      = -(∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D)) := by
    calc (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
        = (-1 : ℂ) * ∑ r : Polynomial.degreeLT F d,
            etaQ (F := F) (Polynomial.resultant r.1 D) := hT
      _ = -(∑ r : Polynomial.degreeLT F d,
            etaQ (F := F) (Polynomial.resultant r.1 D)) := by ring
  have hsum : (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D))
      + (∑ r : Polynomial.degreeLT F d, etaQ (F := F) (Polynomial.resultant r.1 D)) = 0 :=
    (eq_neg_iff_add_eq_zero).mp hzero
  have h2' : (2 : ℂ) * (∑ r : Polynomial.degreeLT F d,
      etaQ (F := F) (Polynomial.resultant r.1 D)) = 0 := by
    rw [two_mul]
    exact hsum
  exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

/-- 见证元 ⇒ **Dirichlet 系数在 `n ≥ d` 处消失**。 -/
theorem AQ_chiResC_eq_zero_of_witness {p : ℕ} [Fact p.Prime] [CharP F p]
    {D : F[X]} {d : ℕ} (hev : Even d) (hD : D.Monic) (hd : D.natDegree = d) (hd0 : 0 < d)
    {u : F[X]} (hudeg : u.natDegree < d) (hcop : IsCoprime u D)
    (hchi : etaQ (F := F) (Polynomial.resultant u D) = -1)
    {n : ℕ} (hn : d ≤ n) : AQ (chiResC D) n = 0 :=
  AQ_chiResC_eq_zero_of_even hev hD hd hd0
    (sum_degreeLT_eq_zero_of_witness hev hD hd hd0 hudeg hcop hchi) hn

/-- 见证元 ⇒ **`L(1) = 0`**。 -/
theorem sum_AQ_eq_zero_of_witness {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {D : F[X]} {d : ℕ} (hev : Even d) (hD : D.Monic) (hd : D.natDegree = d)
    (hd0 : 0 < d) {u : F[X]} (hudeg : u.natDegree < d) (hcop : IsCoprime u D)
    (hchi : etaQ (F := F) (Polynomial.resultant u D) = -1) :
    (∑ n ∈ Finset.range d, AQ (chiResC D) n) = 0 :=
  sum_AQ_eq_zero_of_even hp2 hd hd0 hev
    (sum_degreeLT_eq_zero_of_witness hev hD hd hd0 hudeg hcop hchi)

end FormalDerivativeRiemann
