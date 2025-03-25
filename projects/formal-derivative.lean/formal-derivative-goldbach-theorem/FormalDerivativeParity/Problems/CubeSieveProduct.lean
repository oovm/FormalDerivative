import FormalDerivativeParity.Problems.CubeSievePair

/-!
# 一般平方自由模数的局部因子

`CubeSievePair` 处理两个互素模数。本模块把结论推广到任意有限个两两不同的首一不可约模：
联合坏类 `{A : deg A < h | ∀ L ∈ S, L ∣ A³ - c L}` 是一个模 `∏_{L ∈ S} L` 的陪集。
因此（解存在时）它的基数恰为

`3 ^ (h - ∑_{L ∈ S} deg L)`，

解不存在时为零，于是无条件地有上界 `≤ 3 ^ (h - ∑ deg L)`（`card_bad_cube_prod_le`）。

证明与配对情形同构：三次根唯一性给出 `A ≡ A₀ (mod L)`；两两互素把诸条件合成
`∏ L ∣ A - A₀`；`A ↦ (A - A₀) /ₘ ∏L` 与 `Q ↦ A₀ + (∏L)·Q` 互逆，给出到
`degreeLT (h - ∑ deg L)` 的双射。这说明筛法的局部因子在平方自由模数上可乘：
每个模 `L` 贡献因子 `3 ^ (-deg L)`。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- 不同首一不可约模两两互素。 -/
theorem pairwise_coprime_of_monic_irreducible {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L) :
    (S : Set (ZMod 3)[X]).Pairwise (fun L L' => IsCoprime L L') := by
  intro L hL L' hL' hLL'
  rw [(hirr L hL).coprime_iff_not_dvd]
  intro hdvd
  exact hLL' (eq_of_monic_of_associated (hmono L hL) (hmono L' hL')
    ((hirr L hL).associated_of_dvd (hirr L' hL') hdvd))

/-- 一般平方自由模数的局部因子：坏类非空时，联合坏类是一个模 `∏ L` 的陪集，
基数为 `3 ^ (h - ∑ deg L)`。 -/
theorem card_bad_cube_prod_eq {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h)
    (hne : ∃ A : Polynomial.degreeLT (ZMod 3) h,
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L}
      = 3 ^ (h - ∑ L ∈ S, L.natDegree) := by
  classical
  obtain ⟨A₀, hA₀⟩ := hne
  have hMmono : (∏ L ∈ S, L).Monic := monic_prod_of_monic S (fun L => L) hmono
  have hMdeg : (∏ L ∈ S, L).natDegree = ∑ L ∈ S, L.natDegree := by
    rw [natDegree_prod]
    intro L hL
    exact (hmono L hL).ne_zero
  have hcop : (S : Set (ZMod 3)[X]).Pairwise (fun L L' => IsCoprime L L') :=
    pairwise_coprime_of_monic_irreducible hmono hirr
  -- 解集里每个 `A` 都与 `A₀` 模 `∏ L` 同余
  have hsub : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L},
      (∏ L ∈ S, L) ∣ (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
    intro A
    refine Finset.prod_dvd_of_coprime hcop (fun L hL => ?_)
    exact dvd_sub_of_cube_sub_dvd (hirr L hL) (A.2 L hL) (hA₀ L hL)
  have hdecomp : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L},
      (∏ L ∈ S, L) * (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ (∏ L ∈ S, L)) =
        (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
    intro A
    have hmod : ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) %ₘ (∏ L ∈ S, L) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hMmono).mpr (hsub A)
    have h' := ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])).modByMonic_add_div (∏ L ∈ S, L)
    rw [hmod, zero_add] at h'
    exact h'
  -- 解集到 `deg < h - ∑ deg L` 的映射
  let f : {A : Polynomial.degreeLT (ZMod 3) h //
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} →
      Polynomial.degreeLT (ZMod 3) (h - ∑ L ∈ S, L.natDegree) :=
    fun A => ⟨((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ (∏ L ∈ S, L),
      mem_degreeLT.mpr (natDegree_divByMonic_lt hMmono hMdeg hsum
        (mem_degreeLT.mp A.1.2) (mem_degreeLT.mp A₀.2) (hsub A))⟩
  -- 逆映射：`Q ↦ A₀ + (∏ L) * Q`
  have hmem : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - ∑ L ∈ S, L.natDegree),
      ((A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X])).degree <
        ((h : ℕ) : WithBot ℕ) := by
    intro Q
    rcases eq_or_ne (Q : (ZMod 3)[X]) 0 with hQ | hQ
    · rw [hQ, mul_zero, add_zero]
      exact mem_degreeLT.mp A₀.2
    · have hQlt : (Q : (ZMod 3)[X]).natDegree < h - ∑ L ∈ S, L.natDegree := by
        have h := mem_degreeLT.mp Q.2
        rw [degree_eq_natDegree hQ] at h
        exact_mod_cast h
      have hMQ : ((∏ L ∈ S, L) * (Q : (ZMod 3)[X])).natDegree < h := by
        rw [hMmono.natDegree_mul' hQ, hMdeg]
        omega
      have h2 : ((∏ L ∈ S, L) * (Q : (ZMod 3)[X])).degree < ((h : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hMmono.ne_zero hQ)]
        exact_mod_cast hMQ
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (mem_degreeLT.mp A₀.2) h2)
  have hcond : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - ∑ L ∈ S, L.natDegree),
      ∀ L ∈ S, L ∣ ((A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X])) ^ 3 - c L := by
    intro Q L hL
    have hcube : ((A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X])) ^ 3 =
        (A₀ : (ZMod 3)[X]) ^ 3 + ((∏ L ∈ S, L) * (Q : (ZMod 3)[X])) ^ 3 := by
      rw [add_pow_char]
    have hdvdM : L ∣ (∏ L' ∈ S, L') := Finset.dvd_prod_of_mem (fun L' => L') hL
    have hdvd : L ∣ ((∏ L' ∈ S, L') * (Q : (ZMod 3)[X])) ^ 3 :=
      dvd_pow (hdvdM.mul_right (Q : (ZMod 3)[X])) (by norm_num)
    have heq : ((A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X])) ^ 3 - c L =
        ((∏ L ∈ S, L) * (Q : (ZMod 3)[X])) ^ 3 + ((A₀ : (ZMod 3)[X]) ^ 3 - c L) := by
      rw [hcube]
      ring
    rw [heq]
    exact dvd_add hdvd (hA₀ L hL)
  let g : Polynomial.degreeLT (ZMod 3) (h - ∑ L ∈ S, L.natDegree) →
      {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} :=
    fun Q => ⟨⟨(A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X]),
      mem_degreeLT.mpr (hmem Q)⟩, hcond Q⟩
  have hgf : ∀ Q, f (g Q) = Q := by
    intro Q
    apply Subtype.ext
    show ((A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) * (Q : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ
       (∏ L ∈ S, L) = (Q : (ZMod 3)[X])
    rw [add_sub_cancel_left,
      Polynomial.mul_divByMonic_cancel_left (Q : (ZMod 3)[X]) hMmono]
  have hfg : ∀ A, g (f A) = A := by
    intro A
    apply Subtype.ext
    apply Subtype.ext
    show (A₀ : (ZMod 3)[X]) + (∏ L ∈ S, L) *
       (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ (∏ L ∈ S, L)) =
      (A.1 : (ZMod 3)[X])
    rw [hdecomp A]
    ring
  have hcard : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L}
      = Nat.card (Polynomial.degreeLT (ZMod 3) (h - ∑ L ∈ S, L.natDegree)) :=
    Nat.card_congr
      { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
  rw [hcard, Nat.card_eq_fintype_card, card_degreeLT]

/-- 一般平方自由模数的局部因子上界（不假设解存在）。 -/
theorem card_bad_cube_prod_le {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : (∑ L ∈ S, L.natDegree) ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L}
      ≤ 3 ^ (h - ∑ L ∈ S, L.natDegree) := by
  classical
  by_cases hne : ∃ A : Polynomial.degreeLT (ZMod 3) h,
      ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L
  · rw [card_bad_cube_prod_eq hmono hirr c hsum hne]
  · haveI : IsEmpty {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} :=
      ⟨fun A => hne ⟨A.1, A.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

-- 公理审计
#print axioms pairwise_coprime_of_monic_irreducible
#print axioms card_bad_cube_prod_eq
#print axioms card_bad_cube_prod_le

end FormalDerivativeParity
