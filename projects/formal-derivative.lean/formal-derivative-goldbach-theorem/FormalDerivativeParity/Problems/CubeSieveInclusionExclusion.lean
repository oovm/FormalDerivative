import FormalDerivativeParity.Problems.CubeSievePairExact

/-!
# 一般阶的精确筛法：幂集容斥

`CubeSievePairExact` 给出了两个模数的精确筛法公式。本模块把它升到任意有限阶：

* `prod_one_sub_expand`：幂集展开 `∏_{L∈S}(1 - f L) = Σ_{T⊆S} (-1)^{|T|} ∏_{L∈T} f L`；
* `card_good_prod_eq`：设 `S` 中都是不同的首一不可约模，`c` 是任意常数族，
  `∑_{L∈S} deg L ≤ h`，则
  `# {A : deg A < h | ∀ L ∈ S, L ∤ A³ - c L}
     = Σ_{T⊆S} (-1)^{|T|} 3^{h - ∑_{L∈T} deg L}`。

证明：对每个 `A` 把指示函数之积按幂集展开，再交换求和次序；每个子集 `T` 的联合坏类
基数由 `card_bad_cube_prod` 精确给出 `3^{h-Σ_T}`（`Σ_T ≤ h` 由 `Σ_S ≤ h` 保证）。
这是该设定下的“基本引理”等式形式：只要总模数次数不超过样本次数，筛法没有误差项。
另外 `card_good_prod_mul` 给出无分母的乘积形式
`#good · 3^{Σ_S} = 3^h ∏_{L∈S} (3^{deg L} - 1)`，即筛后密度恰为
`∏_{L∈S} (1 - 3^{-deg L})`。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

/-- 幂集展开：`∏_{L∈S} (1 - f L) = Σ_{T⊆S} (-1)^{|T|} ∏_{L∈T} f L`。 -/
theorem prod_one_sub_expand {S : Finset (ZMod 3)[X]} (f : (ZMod 3)[X] → ℤ) :
    ∏ L ∈ S, (1 - f L) = ∑ T ∈ S.powerset, (-1) ^ T.card * ∏ L ∈ T, f L := by
  rw [Finset.prod_sub (fun _ => (1 : ℤ)) f S]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_const_one]
  ring

/-- 一般阶的精确筛法公式（幂集容斥形式）。 -/
theorem card_good_prod_eq {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : ∑ L ∈ S, L.natDegree ≤ h) :
    (Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} : ℤ)
      = ∑ T ∈ S.powerset, (-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree) := by
  classical
  let b : Polynomial.degreeLT (ZMod 3) h → (ZMod 3)[X] → ℤ :=
    fun A L => if L ∣ (A : (ZMod 3)[X]) ^ 3 - c L then 1 else 0
  -- 每个 `A` 的指示函数之积是“全避开”的指示函数
  have hprodS : ∀ A : Polynomial.degreeLT (ZMod 3) h,
      ∏ L ∈ S, (1 - b A L)
        = if (∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L) then (1 : ℤ) else 0 := by
    intro A
    by_cases h : ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun L hL => ?_)
      change (1 : ℤ) - (if L ∣ (A : (ZMod 3)[X]) ^ 3 - c L then (1 : ℤ) else 0) = 1
      rw [if_neg (h L hL)]
      norm_num
    · rw [if_neg h]
      push Not at h
      obtain ⟨L, hL, hdvd⟩ := h
      exact Finset.prod_eq_zero hL (by
        change (1 : ℤ) - (if L ∣ (A : (ZMod 3)[X]) ^ 3 - c L then (1 : ℤ) else 0) = 0
        rw [if_pos hdvd]
        norm_num)
  -- 固定子集 `T`，指示函数之积是“联合坏类”的指示函数
  have hprodT : ∀ (T : Finset (ZMod 3)[X]) (A : Polynomial.degreeLT (ZMod 3) h),
      ∏ L ∈ T, b A L
        = if (∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L) then (1 : ℤ) else 0 := by
    intro T A
    by_cases h : ∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun L hL => ?_)
      change (if L ∣ (A : (ZMod 3)[X]) ^ 3 - c L then (1 : ℤ) else 0) = 1
      rw [if_pos (h L hL)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨L, hL, hdvd⟩ := h
      exact Finset.prod_eq_zero hL (by
        change (if L ∣ (A : (ZMod 3)[X]) ^ 3 - c L then (1 : ℤ) else 0) = 0
        rw [if_neg hdvd])
  -- 每个子集的联合坏类基数
  have hinner : ∀ T ∈ S.powerset,
      ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ T, b A L
        = (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree) := by
    intro T hT
    have hsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hsumT : ∑ L ∈ T, L.natDegree ≤ h :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)) hsum
    have hcard := card_bad_cube_prod (fun L hL => hmono L (hsub hL))
      (fun L hL => hirr L (hsub hL)) c hsumT
    have hind : ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ T, b A L
        = ((Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
            ∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L)).card : ℤ) := by
      calc ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ T, b A L
          = ∑ A : Polynomial.degreeLT (ZMod 3) h,
              if (∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L) then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl (fun A _ => hprodT T A)
        _ = ((Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
              ∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L)).card : ℤ) := by
            rw [← Finset.sum_filter]
            simp
    rw [hind]
    have hcast : ((Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
        ∀ L ∈ T, L ∣ (A : (ZMod 3)[X]) ^ 3 - c L)).card : ℤ)
        = ((3 : ℕ) ^ (h - ∑ L ∈ T, L.natDegree) : ℤ) := by
      congr 1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hcard
    rw [hcast]
    push_cast
    ring
  -- 幂集展开并交换求和
  have hmain : ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ S, (1 - b A L)
      = ∑ T ∈ S.powerset, (-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree) := by
    calc ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ S, (1 - b A L)
        = ∑ A : Polynomial.degreeLT (ZMod 3) h,
            ∑ T ∈ S.powerset, (-1) ^ T.card * ∏ L ∈ T, b A L :=
          Finset.sum_congr rfl (fun A _ => prod_one_sub_expand (b A))
      _ = ∑ T ∈ S.powerset,
            ∑ A : Polynomial.degreeLT (ZMod 3) h, (-1) ^ T.card * ∏ L ∈ T, b A L :=
          Finset.sum_comm
      _ = ∑ T ∈ S.powerset, (-1) ^ T.card *
            ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ T, b A L := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ T ∈ S.powerset, (-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [hinner T hT]
  -- 左端化为筛后计数
  have hgood : ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ S, (1 - b A L)
      = (Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
          ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} : ℤ) := by
    calc ∑ A : Polynomial.degreeLT (ZMod 3) h, ∏ L ∈ S, (1 - b A L)
        = ∑ A : Polynomial.degreeLT (ZMod 3) h,
            if (∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L) then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl (fun A _ => hprodS A)
      _ = ((Finset.univ.filter (fun A : Polynomial.degreeLT (ZMod 3) h =>
            ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L)).card : ℤ) := by
          rw [← Finset.sum_filter]
          simp
      _ = (Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
            ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} : ℤ) := by
          congr 1
          rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact hgood.symm.trans hmain

/-- 无分母的乘积形式：`#good · 3^{Σ_S} = 3^h · ∏ (3^{deg L} - 1)`，
即筛后密度恰为 `∏_{L∈S} (1 - 3^{-deg L})`。 -/
theorem card_good_prod_mul {S : Finset (ZMod 3)[X]}
    (hmono : ∀ L ∈ S, L.Monic) (hirr : ∀ L ∈ S, Irreducible L)
    (c : (ZMod 3)[X] → (ZMod 3)[X]) {h : ℕ}
    (hsum : ∑ L ∈ S, L.natDegree ≤ h) :
    (Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        ∀ L ∈ S, ¬ L ∣ (A : (ZMod 3)[X]) ^ 3 - c L} : ℤ) * (3 : ℤ) ^ (∑ L ∈ S, L.natDegree)
      = (3 : ℤ) ^ h * ∏ L ∈ S, ((3 : ℤ) ^ L.natDegree - 1) := by
  classical
  rw [card_good_prod_eq hmono hirr c hsum, Finset.sum_mul]
  have hstep : ∀ T ∈ S.powerset,
      ((-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree)) *
          (3 : ℤ) ^ (∑ L ∈ S, L.natDegree)
        = (3 : ℤ) ^ h * ((-1) ^ T.card * ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree) := by
    intro T hT
    have hsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hle : ∑ L ∈ T, L.natDegree ≤ ∑ L ∈ S, L.natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hleg : ∑ L ∈ T, L.natDegree ≤ h := le_trans hle hsum
    have hd : ∑ L ∈ S, L.natDegree - ∑ L ∈ T, L.natDegree = ∑ L ∈ S \ T, L.natDegree := by
      have h := Finset.sum_sdiff hsub (f := fun L => L.natDegree)
      omega
    have hexp : (h - ∑ L ∈ T, L.natDegree) + ∑ L ∈ S, L.natDegree
        = h + (∑ L ∈ S, L.natDegree - ∑ L ∈ T, L.natDegree) := by omega
    calc ((-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree)) *
          (3 : ℤ) ^ (∑ L ∈ S, L.natDegree)
        = (-1) ^ T.card * ((3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree) *
            (3 : ℤ) ^ (∑ L ∈ S, L.natDegree)) := by ring
      _ = (-1) ^ T.card * (3 : ℤ) ^ ((h - ∑ L ∈ T, L.natDegree) +
            ∑ L ∈ S, L.natDegree) := by rw [← pow_add]
      _ = (-1) ^ T.card * (3 : ℤ) ^ (h + (∑ L ∈ S, L.natDegree -
            ∑ L ∈ T, L.natDegree)) := by rw [hexp]
      _ = (-1) ^ T.card * ((3 : ℤ) ^ h *
            (3 : ℤ) ^ (∑ L ∈ S \ T, L.natDegree)) := by rw [pow_add, hd]
      _ = (-1) ^ T.card * ((3 : ℤ) ^ h *
            ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree) := by
          rw [← Finset.prod_pow_eq_pow_sum]
      _ = (3 : ℤ) ^ h * ((-1) ^ T.card *
            ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree) := by ring
  have hprod : ∏ L ∈ S, ((3 : ℤ) ^ L.natDegree - 1)
      = ∑ T ∈ S.powerset, (-1) ^ T.card * ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree := by
    rw [Finset.prod_sub (fun L => (3 : ℤ) ^ L.natDegree) (fun _ => (1 : ℤ)) S]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_const_one]
    ring
  calc ∑ T ∈ S.powerset, ((-1) ^ T.card * (3 : ℤ) ^ (h - ∑ L ∈ T, L.natDegree)) *
        (3 : ℤ) ^ (∑ L ∈ S, L.natDegree)
      = ∑ T ∈ S.powerset, (3 : ℤ) ^ h * ((-1) ^ T.card *
          ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree) := Finset.sum_congr rfl hstep
    _ = (3 : ℤ) ^ h * ∑ T ∈ S.powerset, ((-1) ^ T.card *
          ∏ L ∈ S \ T, (3 : ℤ) ^ L.natDegree) := by rw [Finset.mul_sum]
    _ = (3 : ℤ) ^ h * ∏ L ∈ S, ((3 : ℤ) ^ L.natDegree - 1) := by rw [hprod]

-- 公理审计
#print axioms prod_one_sub_expand
#print axioms card_good_prod_eq
#print axioms card_good_prod_mul

end FormalDerivativeParity

