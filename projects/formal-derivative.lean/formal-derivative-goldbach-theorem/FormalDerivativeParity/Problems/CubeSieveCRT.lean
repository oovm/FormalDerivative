import FormalDerivativeParity.Problems.CubeSieveExact

/-!
# 平方自由系统的 CRT 可解性

`CubeSieveExact` 证明单个不可约模的立方同余总有解。本模块把它推到有限个两两不同的模：

* `exists_dvd_cube_finset`：给定两两不同的首一不可约模 `L`（`L ∈ S`）与常数族 `c L`，
  同余组 `A³ ≡ c L (mod L)`（`L ∈ S`）有解。
  归纳步把 `L₀` 的条件化为 `L₀ ∣ (M·S)³ - d`（`M = ∏_{L∈S'} L`）：
  `S ↦ (M·S)³ %ₘ L₀` 在 `degreeLT (deg L₀)` 上单射（若两个像相同，
  `L₀ ∣ M(S₁-S₂)³`；由 `IsCoprime L₀ M` 得 `L₀ ∣ S₁-S₂`，次数又都小于 `deg L₀`），
  有限类型上单射即满射。
* `exists_cube_solution_degreeLT`：解可以取在 `deg A < h` 的样本里（只要 `∑ deg L ≤ h`）：
  把任意解模 `∏ L` 约化。
* `card_bad_cube_prod`：于是 `CubeSieveProduct` 的精确局部因子不需要“解存在”前提：
  `q = 3` 时局部系统总可解。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- 平方自由模数系统的立方同余组总有解。 -/
theorem exists_dvd_cube_finset {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) :
    ∃ A : (ZMod 3)[X], ∀ L ∈ S, L ∣ A ^ 3 - c L := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert L₀ S' hL₀ ih =>
      have hmono' : ∀ L ∈ S', L.Monic := fun L hL => hmono L (Finset.mem_insert_of_mem hL)
      have hirr' : ∀ L ∈ S', Irreducible L := fun L hL => hirr L (Finset.mem_insert_of_mem hL)
      obtain ⟨A', hA'⟩ := ih hmono' hirr'
      have hL₀mono : L₀.Monic := hmono L₀ (Finset.mem_insert_self L₀ S')
      have hL₀irr : Irreducible L₀ := hirr L₀ (Finset.mem_insert_self L₀ S')
      -- `L₀` 与其余模数的乘积互素
      have hcop : IsCoprime L₀ (∏ L ∈ S', L) := by
        refine IsCoprime.prod_right (fun L' hL' => ?_)
        have hL'mem : L' ∈ insert L₀ S' := Finset.mem_insert_of_mem hL'
        rw [hL₀irr.coprime_iff_not_dvd]
        intro hdvd
        exact (ne_of_mem_of_not_mem hL' hL₀)
          (eq_of_monic_of_associated hL₀mono (hmono L' hL'mem)
            (hL₀irr.associated_of_dvd (hirr L' hL'mem) hdvd)).symm
      -- 固定其余模数后，`L₀` 的立方条件在 `deg < deg L₀` 上恰有一个解类
      let φ : Polynomial.degreeLT (ZMod 3) L₀.natDegree →
          Polynomial.degreeLT (ZMod 3) L₀.natDegree :=
        fun S => ⟨(((∏ L ∈ S', L) * (S : (ZMod 3)[X])) ^ 3) %ₘ L₀,
          mem_degreeLT.mpr (by
            have h := degree_modByMonic_lt (((∏ L ∈ S', L) * (S : (ZMod 3)[X])) ^ 3) hL₀mono
            rwa [degree_eq_natDegree hL₀mono.ne_zero] at h)⟩
      have hinj : Function.Injective φ := by
        intro S₁ S₂ h
        have hmod : (((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X])) ^ 3) %ₘ L₀ =
            (((∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3) %ₘ L₀ := congrArg Subtype.val h
        have hdvd3 : L₀ ∣ (((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X]) -
            (∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3) := by
          have h1 : L₀ ∣ (((∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
              ((∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3) := dvd_modByMonic_sub _ _
          have h2 : L₀ ∣ (((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
              ((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X])) ^ 3) := dvd_modByMonic_sub _ _
          have heq : ((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X]) -
              (∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3 =
              -(((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
                ((∏ L ∈ S', L) * (S₁ : (ZMod 3)[X])) ^ 3) +
              (((∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
                ((∏ L ∈ S', L) * (S₂ : (ZMod 3)[X])) ^ 3) := by
            rw [sub_pow_char, hmod]
            ring
          rw [heq]
          exact dvd_add (dvd_neg.mpr h2) h1
        have hdvdM : L₀ ∣ (∏ L ∈ S', L) * ((S₁ : (ZMod 3)[X]) - (S₂ : (ZMod 3)[X])) := by
          have h' := (irreducible_iff_prime.mp hL₀irr).dvd_of_dvd_pow hdvd3
          convert h' using 2
          ring
        have hdvdsub : L₀ ∣ (S₁ : (ZMod 3)[X]) - (S₂ : (ZMod 3)[X]) :=
          hcop.dvd_of_dvd_mul_left hdvdM
        have hdeg : ((S₁ : (ZMod 3)[X]) - (S₂ : (ZMod 3)[X])).degree < L₀.degree := by
          rw [degree_eq_natDegree hL₀mono.ne_zero]
          exact lt_of_le_of_lt (degree_sub_le _ _)
            (max_lt (mem_degreeLT.mp S₁.2) (mem_degreeLT.mp S₂.2))
        have hzero : (S₁ : (ZMod 3)[X]) - (S₂ : (ZMod 3)[X]) = 0 :=
          eq_zero_of_dvd_of_degree_lt hdvdsub hdeg
        exact Subtype.ext (sub_eq_zero.mp hzero)
      have hsurj : Function.Surjective φ := Finite.surjective_of_injective hinj
      -- 取 `L₀` 的目标余类
      have htmem : ((c L₀ - A' ^ 3) %ₘ L₀).degree < ((L₀.natDegree : ℕ) : WithBot ℕ) := by
        have h := degree_modByMonic_lt (c L₀ - A' ^ 3) hL₀mono
        rwa [degree_eq_natDegree hL₀mono.ne_zero] at h
      obtain ⟨S₀, hS₀⟩ := hsurj ⟨(c L₀ - A' ^ 3) %ₘ L₀, mem_degreeLT.mpr htmem⟩
      have hS₀mod : (((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3) %ₘ L₀ =
          (c L₀ - A' ^ 3) %ₘ L₀ := congrArg Subtype.val hS₀
      have hL₀cond : L₀ ∣ ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 - (c L₀ - A' ^ 3) := by
        have h1 : L₀ ∣ (((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
            ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3) := dvd_modByMonic_sub _ _
        have h2 : L₀ ∣ (c L₀ - A' ^ 3) %ₘ L₀ - (c L₀ - A' ^ 3) := dvd_modByMonic_sub _ _
        have heq : ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 - (c L₀ - A' ^ 3) =
            -(((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 %ₘ L₀ -
              ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3) +
            ((c L₀ - A' ^ 3) %ₘ L₀ - (c L₀ - A' ^ 3)) := by
          rw [hS₀mod]
          ring
        rw [heq]
        exact dvd_add (dvd_neg.mpr h1) h2
      -- 组装：`A' + M·S₀`
      refine ⟨A' + (∏ L ∈ S', L) * (S₀ : (ZMod 3)[X]), fun L hL => ?_⟩
      rcases Finset.mem_insert.mp hL with hEq | hL'S
      · rw [hEq]
        have hcube : (A' + (∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 =
            A' ^ 3 + ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 := by
          rw [add_pow_char]
        have heq : (A' + (∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 - c L₀ =
            ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 - (c L₀ - A' ^ 3) := by
          rw [hcube]
          ring
        rw [heq]
        exact hL₀cond
      · have hdvdM : L ∣ ∏ L' ∈ S', L' := Finset.dvd_prod_of_mem (fun L' => L') hL'S
        have hdvd : L ∣ ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 :=
          dvd_pow (hdvdM.mul_right (S₀ : (ZMod 3)[X])) (by norm_num)
        have hcube : (A' + (∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 =
            A' ^ 3 + ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 := by
          rw [add_pow_char]
        have heq : (A' + (∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 - c L =
            ((∏ L ∈ S', L) * (S₀ : (ZMod 3)[X])) ^ 3 + (A' ^ 3 - c L) := by
          rw [hcube]
          ring
        rw [heq]
        exact dvd_add hdvd (hA' L hL'S)

/-- 平方自由系统的解可以取在 `deg A < h` 的样本里（只要 `∑ deg L ≤ h`）。 -/
theorem exists_cube_solution_degreeLT {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h) :
    ∃ A : Polynomial.degreeLT (ZMod 3) h, ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L := by
  classical
  obtain ⟨A₁, hA₁⟩ := exists_dvd_cube_finset hmono hirr c
  have hMmono : (∏ L ∈ S, L).Monic := monic_prod_of_monic S (fun L => L) hmono
  have hMdeg : (∏ L ∈ S, L).natDegree = ∑ L ∈ S, L.natDegree := by
    rw [natDegree_prod]
    intro L hL
    exact (hmono L hL).ne_zero
  have hdeg : (A₁ %ₘ ∏ L ∈ S, L).degree < ((h : ℕ) : WithBot ℕ) := by
    have h := degree_modByMonic_lt A₁ hMmono
    rw [degree_eq_natDegree hMmono.ne_zero, hMdeg] at h
    exact lt_of_lt_of_le h (by exact_mod_cast hsum)
  refine ⟨⟨A₁ %ₘ ∏ L ∈ S, L, mem_degreeLT.mpr hdeg⟩, fun L hL => ?_⟩
  have hprod : L ∣ ∏ L' ∈ S, L' := Finset.dvd_prod_of_mem (fun L' => L') hL
  have h1 : L ∣ (A₁ %ₘ ∏ L ∈ S, L) - A₁ :=
    hprod.trans (dvd_modByMonic_sub A₁ (∏ L ∈ S, L))
  have h2 : L ∣ (A₁ %ₘ ∏ L ∈ S, L) ^ 3 - A₁ ^ 3 := by
    have h3 : (A₁ %ₘ ∏ L ∈ S, L) ^ 3 - A₁ ^ 3 = ((A₁ %ₘ ∏ L ∈ S, L) - A₁) ^ 3 := by
      rw [sub_pow_char]
    rw [h3]
    exact dvd_pow h1 (by norm_num)
  have h4 : L ∣ (A₁ %ₘ ∏ L ∈ S, L) ^ 3 - A₁ ^ 3 + (A₁ ^ 3 - c L) := dvd_add h2 (hA₁ L hL)
  convert h4 using 1
  ring

/-- 平方自由模数的局部因子（无条件形式）：`q = 3` 时局部系统总可解，
故计数恰为 `3 ^ (h - ∑ deg L)`。 -/
theorem card_bad_cube_prod {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L}
      = 3 ^ (h - ∑ L ∈ S, L.natDegree) :=
  card_bad_cube_prod_eq hmono hirr c hsum (exists_cube_solution_degreeLT hmono hirr c hsum)

-- 公理审计
#print axioms exists_dvd_cube_finset
#print axioms exists_cube_solution_degreeLT
#print axioms card_bad_cube_prod

end FormalDerivativeParity
