import FormalDerivativeSchanuel.Positive.PellarinPoles

/-!
# 单极点有理函数的留数泛函

对有限指标集 `s` 与单射 `f : κ → U`，把

`N / ∏_{i∈s}(X - f i)`

在第 `i` 个单极点处的留数定义为 `N(f i) / ∏_{j≠i}(f i - f j)`。本模块证明
部分分式分解（分子次数小于分母次数时），并由此得到初等留数定理：当分子次数
还小于 `#s - 1` 时，所有单极点留数之和为零。

随后把该泛函实例化到 Pellarin 插值项 `β^{q^h}/∏_{j<h}(t-θ^{q^{j+1}})`：
每个极点的留数正好是 `-poleResidueTerm`，于是"每个插值项在所有极点上的留数
和为零"成为可直接检查的恒等式。这一层只处理有理函数；把无穷 Pellarin 级数
与亚纯延拓连接起来仍需额外的函数层，不在这里假定。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinRationalResidue

open Polynomial

/-! ## 抽象留数泛函 -/

variable {U : Type*} [Field U]

/-- 有理函数 `N / ∏_{i∈s}(X - f i)` 在单极点 `f i` 处的留数。 -/
noncomputable def residueAt {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (f : κ → U) (N : U[X]) (i : κ) : U :=
  N.eval (f i) / ∏ j ∈ s.erase i, (f i - f j)

/-- 去掉第 `i` 个因子后的分母乘积非零。 -/
theorem prod_sub_ne_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → U)
    (hf : Set.InjOn f ↑s) {i : κ} (hi : i ∈ s) :
    (∏ j ∈ s.erase i, (f i - f j)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
  exact sub_ne_zero.mpr fun hEq => hji (hf hi hjs hEq).symm

/-- 若 `f` 在 `s` 上单射且每个 `f i` 都是 `p` 的根，则 `∏(X - f i)` 整除 `p`。 -/
theorem prod_X_sub_C_dvd_of_isRoot {κ : Type*} [DecidableEq κ] :
    ∀ (s : Finset κ) (f : κ → U) (p : U[X]),
      Set.InjOn f ↑s → (∀ i ∈ s, p.IsRoot (f i)) →
        (∏ i ∈ s, (X - C (f i))) ∣ p := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro f p _ _
      simp
  | insert a s ha ih =>
      intro f p hf h
      rw [Finset.prod_insert ha]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (h a (Finset.mem_insert_self a s))
      have hfs : Set.InjOn f ↑s := hf.mono (by
        intro x hx
        exact Finset.mem_insert_of_mem hx)
      have hqroot : ∀ b ∈ s, q.IsRoot (f b) := by
        intro b hb
        have hpb : p.IsRoot (f b) := h b (Finset.mem_insert_of_mem hb)
        have hba : f b ≠ f a := by
          intro hEq
          have hbeq : b = a :=
            hf (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self a s) hEq
          exact ha (hbeq ▸ hb)
        have hval : (f b - f a) * q.eval (f b) = 0 := by
          have hzero : p.eval (f b) = 0 := hpb
          rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hzero
          exact hzero
        rcases mul_eq_zero.mp hval with h1 | h1
        · exact absurd (sub_eq_zero.mp h1) hba
        · exact h1
      obtain ⟨r, hr⟩ := ih f q hfs hqroot
      exact ⟨r, by rw [hq, hr, mul_assoc]⟩

/-- **部分分式分解**：分子次数小于极点数时，
`N = Σ_i Res_i · ∏_{j≠i}(X - f j)`。 -/
theorem partial_fraction {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → U)
    (hf : Set.InjOn f ↑s) (N : U[X]) (hN : N.natDegree < s.card) :
    N = ∑ i ∈ s, C (residueAt s f N i) * ∏ j ∈ s.erase i, (X - C (f j)) := by
  classical
  set L : U[X] := ∑ i ∈ s, C (residueAt s f N i) * ∏ j ∈ s.erase i, (X - C (f j)) with hL
  have hev : ∀ i ∈ s, N.eval (f i) = L.eval (f i) := by
    intro i hi
    rw [hL, Polynomial.eval_finsetSum]
    have hclear : ∀ i' ∈ s, i' ≠ i →
        (C (residueAt s f N i') * ∏ j ∈ s.erase i', (X - C (f j))).eval (f i) = 0 := by
      intro i' hi' hne
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hmem : i ∈ s.erase i' := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hi⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    rw [Finset.sum_eq_single_of_mem i hi hclear]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, residueAt]
    exact (div_mul_cancel₀ _ (prod_sub_ne_zero s f hf hi)).symm
  have hroot : ∀ i ∈ s, (N - L).IsRoot (f i) := by
    intro i hi
    show (N - L).eval (f i) = 0
    rw [Polynomial.eval_sub, hev i hi, sub_self]
  have hdvd := prod_X_sub_C_dvd_of_isRoot s f (N - L) hf hroot
  have hpos : 0 < s.card := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h
    · simp [h0] at hN
    · exact h
  have hdegL : L.natDegree ≤ s.card - 1 := by
    rw [hL]
    refine Polynomial.natDegree_sum_le_of_forall_le
      (s := s) (n := s.card - 1)
      (f := fun i => C (residueAt s f N i) * ∏ j ∈ s.erase i, (X - C (f j)))
      (fun i hi => ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, Nat.zero_add,
      Polynomial.natDegree_prod_of_monic (s := s.erase i) (f := fun j => X - C (f j))
        (fun j _ => Polynomial.monic_X_sub_C (f j))]
    simp [Finset.card_erase_of_mem hi]
  have hdeg : (N - L).natDegree < s.card := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_lt_iff]
    exact ⟨hN.trans_le (by omega), hdegL.trans_lt (by omega)⟩
  by_contra hne
  have hMne : N - L ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hMne
  have hQdeg : (∏ i ∈ s, (X - C (f i))).natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic (s := s) (f := fun i => X - C (f i))
      (fun i _ => Polynomial.monic_X_sub_C (f i))]
    simp
  rw [hQdeg] at hle
  exact absurd hdeg (not_lt.mpr hle)

/-- **初等留数定理**：分子次数小于 `#s - 1` 时，所有单极点留数之和为零。 -/
theorem sum_residueAt_eq_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → U)
    (hf : Set.InjOn f ↑s) (N : U[X]) (hN : N.natDegree < s.card - 1) :
    ∑ i ∈ s, residueAt s f N i = 0 := by
  classical
  have hpos : 0 < s.card := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h
    · simp [h0] at hN
    · exact h
  have hcoeff : (∑ i ∈ s, C (residueAt s f N i) * ∏ j ∈ s.erase i, (X - C (f j))).coeff
      (s.card - 1) = ∑ i ∈ s, residueAt s f N i := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ s.erase i, (X - C (f j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (f j))
    have hdeg : (∏ j ∈ s.erase i, (X - C (f j))).natDegree = s.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic (s := s.erase i) (f := fun j => X - C (f j))
        (fun j _ => Polynomial.monic_X_sub_C (f j))]
      simp [Finset.card_erase_of_mem hi]
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  rw [← hcoeff, ← partial_fraction s f hf N (hN.trans_le (Nat.sub_le s.card 1))]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hN

/-! ## Pellarin 插值项的留数 -/

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- 第 `h` 个插值项的第 `j` 个极点 `θ^{q^{j+1}}`（`j < h`）。 -/
noncomputable def polePoint (j : ℕ) : LaurentSeries F :=
  (OmegaGen.thetaG F) ^ (Fintype.card F ^ (j + 1))

/-- 极点映射在 `range h` 上单射。 -/
theorem polePoint_injOn (h : ℕ) :
    Set.InjOn (polePoint F) ↑(Finset.range h) := by
  intro i _ j _ hij
  have hv := congrArg Valued.v hij
  rw [polePoint, polePoint, OmegaGen.v_thetaG_pow, OmegaGen.v_thetaG_pow,
    WithZero.exp_inj] at hv
  have hq : Fintype.card F ^ (i + 1) = Fintype.card F ^ (j + 1) := by
    exact_mod_cast hv
  have heq := Nat.pow_right_injective (OmegaGen.two_le_card F) hq
  omega

/-- 尾部分母非零。 -/
theorem poleTail_ne_zero (hcard : Fintype.card F = p ^ f) (n k : ℕ) :
    OmegaGen.poleTail F n k ≠ 0 := by
  rw [OmegaGen.poleTail_eq F p f hcard n k]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (OmegaGen.carlitzLGen_ne_zero F k))

/-- 去掉一个极点后的乘积等于 `(-1)^{h-1} P_{i+1} T_{i+1,h-i-1}`。 -/
theorem prod_erase_polePoint_eq (h i : ℕ) (hi : i < h) :
    ∏ j ∈ (Finset.range h).erase i, (polePoint F i - polePoint F j)
      = (-1 : LaurentSeries F) ^ (h - 1) *
        (OmegaGen.polePrefix F (i + 1) * OmegaGen.poleTail F (i + 1) (h - (i + 1))) := by
  classical
  set g : ℕ → LaurentSeries F :=
    fun j => if j = i then 1 else polePoint F i - polePoint F j with hg
  have hprod : ∏ j ∈ (Finset.range h).erase i, (polePoint F i - polePoint F j)
      = ∏ j ∈ Finset.range h, g j := by
    have h1 : ∏ j ∈ (Finset.range h).erase i, (polePoint F i - polePoint F j)
        = ∏ j ∈ (Finset.range h).erase i, g j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hg, hji]
    rw [h1]
    exact Finset.prod_subset (Finset.erase_subset i (Finset.range h))
      (fun j hjrange hjnot => by
        have hji : j = i := by
          by_contra hne
          exact hjnot (Finset.mem_erase.mpr ⟨hne, hjrange⟩)
        simp [hg, hji])
  rw [hprod]
  have hneg : ∀ (n : ℕ) (g : ℕ → LaurentSeries F),
      (∏ j ∈ Finset.range n, (-(g j))) = (-1 : LaurentSeries F) ^ n *
        ∏ j ∈ Finset.range n, g j := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]
        ring
  have hprefix : ∏ j ∈ Finset.range i, (polePoint F i - polePoint F j)
      = (-1 : LaurentSeries F) ^ i * OmegaGen.polePrefix F (i + 1) := by
    have h1 : ∏ j ∈ Finset.range i, (polePoint F i - polePoint F j)
        = ∏ j ∈ Finset.range i, (-(polePoint F j - polePoint F i)) := by
      apply Finset.prod_congr rfl
      intro j _
      ring
    rw [h1, hneg i (fun j => polePoint F j - polePoint F i)]
    congr 1
  have htail : ∏ x ∈ Finset.range (h - (i + 1)),
        (polePoint F i - polePoint F (i + 1 + x))
      = (-1 : LaurentSeries F) ^ (h - (i + 1)) *
        OmegaGen.poleTail F (i + 1) (h - (i + 1)) := by
    have h1 : ∏ x ∈ Finset.range (h - (i + 1)),
          (polePoint F i - polePoint F (i + 1 + x))
        = ∏ x ∈ Finset.range (h - (i + 1)),
            (-(polePoint F (i + 1 + x) - polePoint F i)) := by
      apply Finset.prod_congr rfl
      intro x _
      ring
    rw [h1, hneg (h - (i + 1)) (fun x => polePoint F (i + 1 + x) - polePoint F i)]
    congr 1
  have hg_erase : ∏ j ∈ Finset.range i, g j
      = ∏ j ∈ Finset.range i, (polePoint F i - polePoint F j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by
      have := Finset.mem_range.mp hj
      omega
    simp [hg, hji]
  have hg_tail : ∏ x ∈ Finset.range (h - (i + 1)), g (i + 1 + x)
      = ∏ x ∈ Finset.range (h - (i + 1)), (polePoint F i - polePoint F (i + 1 + x)) := by
    apply Finset.prod_congr rfl
    intro x _
    have hne : i + 1 + x ≠ i := by omega
    simp [hg, hne]
  have hmain : (∏ j ∈ Finset.range h, g j)
      = (∏ j ∈ Finset.range i, (polePoint F i - polePoint F j)) * 1 *
        (∏ x ∈ Finset.range (h - (i + 1)),
          (polePoint F i - polePoint F (i + 1 + x))) := by
    conv_lhs => rw [show h = i + 1 + (h - (i + 1)) by omega]
    rw [Finset.prod_range_add, Finset.prod_range_succ, hg_erase, hg_tail]
    simp [hg]
  rw [hmain, hprefix, htail]
  have hik : i + (h - (i + 1)) = h - 1 := by omega
  rw [← hik, pow_add]
  ring

/-- Pellarin 插值项在第 `i` 个极点的留数等于 `-poleResidueTerm`。 -/
theorem residueAt_polePoint_eq_neg_poleResidueTerm
    (hcard : Fintype.card F = p ^ f) (h i : ℕ) (hi : i < h) (β : LaurentSeries F) :
    residueAt (Finset.range h) (polePoint F)
        (Polynomial.C (β ^ (Fintype.card F ^ h))) i
      = - OmegaGen.poleResidueTerm F (i + 1) (h - (i + 1)) β := by
  classical
  have hQT : OmegaGen.polePrefix F (i + 1) * OmegaGen.poleTail F (i + 1) (h - (i + 1)) ≠ 0 :=
    mul_ne_zero (OmegaGen.polePrefix_ne_zero F (i + 1))
      (poleTail_ne_zero F p f hcard (i + 1) (h - (i + 1)))
  have hres := OmegaGen.residue_term_at_pole_eq F p f hcard (i + 1) (h - (i + 1)) β
  rw [show (i + 1) + (h - (i + 1)) = h from by omega] at hres
  rw [residueAt, Polynomial.eval_C, prod_erase_polePoint_eq F h i hi, ← hres]
  have hsign : (-1 : LaurentSeries F) ^ (h - 1) = -((-1) ^ h) := by
    have hh : h = (h - 1) + 1 := by omega
    conv_rhs => rw [hh, pow_succ]
    ring
  rw [hsign, neg_mul, div_eq_mul_inv]
  have hs : ((-1 : LaurentSeries F) ^ h)⁻¹ = (-1) ^ h := by
    rw [← inv_pow, inv_neg_one]
  calc β ^ (Fintype.card F ^ h) *
        (-(((-1 : LaurentSeries F) ^ h) * (OmegaGen.polePrefix F (i + 1) *
          OmegaGen.poleTail F (i + 1) (h - (i + 1)))))⁻¹
      = β ^ (Fintype.card F ^ h) *
          (-((((-1 : LaurentSeries F) ^ h) * (OmegaGen.polePrefix F (i + 1) *
            OmegaGen.poleTail F (i + 1) (h - (i + 1))))⁻¹)) := by rw [inv_neg]
    _ = -(β ^ (Fintype.card F ^ h) *
          ((((-1 : LaurentSeries F) ^ h) * (OmegaGen.polePrefix F (i + 1) *
            OmegaGen.poleTail F (i + 1) (h - (i + 1))))⁻¹)) := by rw [mul_neg]
    _ = -(β ^ (Fintype.card F ^ h) *
          (((-1 : LaurentSeries F) ^ h)⁻¹ *
            (OmegaGen.polePrefix F (i + 1) *
              OmegaGen.poleTail F (i + 1) (h - (i + 1)))⁻¹)) := by rw [mul_inv]
    _ = -(((-1 : LaurentSeries F) ^ h) * β ^ (Fintype.card F ^ h) *
          (OmegaGen.polePrefix F (i + 1) * OmegaGen.poleTail F (i + 1) (h - (i + 1)))⁻¹) := by
      rw [hs, mul_inv]
      ring

/-- **每个插值项在所有极点上的留数之和为零**（`h ≥ 2`）。 -/
theorem sum_poleResidueTerm_diagonal (hcard : Fintype.card F = p ^ f)
    (h : ℕ) (hh : 2 ≤ h) (β : LaurentSeries F) :
    ∑ i ∈ Finset.range h, OmegaGen.poleResidueTerm F (i + 1) (h - (i + 1)) β = 0 := by
  classical
  have hdeg : (Polynomial.C (β ^ (Fintype.card F ^ h))).natDegree
      < (Finset.range h).card - 1 := by
    rw [Polynomial.natDegree_C, Finset.card_range]
    omega
  have hzero := sum_residueAt_eq_zero (Finset.range h) (polePoint F)
    (polePoint_injOn F h) (Polynomial.C (β ^ (Fintype.card F ^ h))) hdeg
  have hcongr : (∑ i ∈ Finset.range h, residueAt (Finset.range h) (polePoint F)
        (Polynomial.C (β ^ (Fintype.card F ^ h))) i)
      = ∑ i ∈ Finset.range h,
          (-(OmegaGen.poleResidueTerm F (i + 1) (h - (i + 1)) β)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact residueAt_polePoint_eq_neg_poleResidueTerm F p f hcard h i
      (Finset.mem_range.mp hi) β
  rw [hcongr, Finset.sum_neg_distrib, neg_eq_zero] at hzero
  exact hzero

end PellarinRationalResidue
end Positive
end FormalDerivativeSchanuel
