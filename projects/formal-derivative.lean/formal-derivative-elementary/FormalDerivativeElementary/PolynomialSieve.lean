import FormalDerivativeElementary.SquarefreePairDensity
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.FieldTheory.Finiteness

/-!
# 函数域上的平方自由对筛：次数盒与固定模数计数

固定有限域 `F`，计数区域为 `F[X]` 中次数 `<d` 的全部多项式，共 `q^d` 个。
本文件先证明任意非零 `g` 的倍数在该区域中的精确数量，为大素数平方尾项
和有限理想周期计数提供共享接口；不声称已经完成函数域自然密度。
-/

namespace FormalDerivativeElementary

open Polynomial

noncomputable section

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [Fintype F]

noncomputable instance instFintypePolynomialDegreeLT (d : ℕ) :
    Fintype (Polynomial.degreeLT F d) := by
  haveI : Finite (Polynomial.degreeLT F d) := Module.finite_of_finite F
  exact Fintype.ofFinite _

/-- 次数 `<d` 的多项式区域的 Nat.card 形式。 -/
theorem card_polynomialDegreeLT_nat (d : ℕ) :
    Nat.card (Polynomial.degreeLT F d) = Fintype.card F ^ d := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  congr 1
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d), Fintype.card_fin]

/-- 次数 `<d` 的多项式区域的基数为 `q^d`。 -/
theorem card_polynomialDegreeLT (d : ℕ) :
    Fintype.card (Polynomial.degreeLT F d) = Fintype.card F ^ d := by
  rw [Fintype.card_eq_nat_card]
  exact card_polynomialDegreeLT_nat F d

/-- 乘以非零 `g` 把次数 `<d-deg g` 的多项式映入次数 `<d` 的区域。 -/
def polynomialMulDegreeLT (g : F[X]) (hg : g ≠ 0) {d : ℕ}
    (hdeg : g.natDegree < d) :
    Polynomial.degreeLT F (d - g.natDegree) →ₗ[F] Polynomial.degreeLT F d where
  toFun f := ⟨g * (f : F[X]), by
    rw [Polynomial.mem_degreeLT]
    by_cases hf0 : (f : F[X]) = 0
    · rw [hf0, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe d
    · have hfdeg : (f : F[X]).natDegree < d - g.natDegree :=
        Polynomial.natDegree_lt_iff_degree_lt hf0 |>.mpr (Polynomial.mem_degreeLT.mp f.2)
      have hmul : (g * (f : F[X])).natDegree < d := by
        rw [Polynomial.natDegree_mul hg hf0]
        omega
      exact (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hg hf0)).mp hmul⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    exact mul_add g _ _
  map_smul' c f := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, Polynomial.smul_eq_C_mul]
    rw [← mul_assoc, mul_comm g (Polynomial.C c), mul_assoc]

theorem polynomialMulDegreeLT_injective (g : F[X]) (hg : g ≠ 0) {d : ℕ}
    (hdeg : g.natDegree < d) :
    Function.Injective (polynomialMulDegreeLT F g hg hdeg) := by
  intro f₁ f₂ h
  apply Subtype.ext
  apply mul_left_cancel₀ hg
  exact congrArg Subtype.val h

/-- 次数盒中被固定非零 `g` 整除的多项式组成的有限集合。 -/
def polynomialDvdFinset (g : F[X]) (d : ℕ) :
    Finset (Polynomial.degreeLT F d) :=
  Finset.univ.filter (fun f => g ∣ (f : F[X]))

/-- 当 `deg g<d` 时，区域内的 `g`-倍数恰为乘法映射的像。 -/
theorem polynomialDvdFinset_eq_image (g : F[X]) (hg : g ≠ 0) {d : ℕ}
    (hdeg : g.natDegree < d) :
    polynomialDvdFinset F g d =
      Finset.univ.image (polynomialMulDegreeLT F g hg hdeg) := by
  ext f
  simp only [polynomialDvdFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  change g ∣ (f : F[X]) ↔
    ∃ h : Polynomial.degreeLT F (d - g.natDegree),
      polynomialMulDegreeLT F g hg hdeg h = f
  constructor
  · rintro ⟨h, hfh⟩
    by_cases hh : h = 0
    · subst h
      simp only [mul_zero] at hfh
      let hzero : Polynomial.degreeLT F (d - g.natDegree) := 0
      refine ⟨hzero, ?_⟩
      apply Subtype.ext
      simpa [hzero] using hfh.symm
    · have hgh0 : g * h ≠ 0 := mul_ne_zero hg hh
      have hf0 : (f : F[X]) ≠ 0 := by rw [hfh]; exact hgh0
      have hfdeg : (f : F[X]).natDegree < d :=
        Polynomial.natDegree_lt_iff_degree_lt hf0 |>.mpr (Polynomial.mem_degreeLT.mp f.2)
      rw [hfh, Polynomial.natDegree_mul hg hh] at hfdeg
      have hquot : h.natDegree < d - g.natDegree := by omega
      let h' : Polynomial.degreeLT F (d - g.natDegree) :=
        ⟨h, Polynomial.mem_degreeLT.mpr
          ((Polynomial.natDegree_lt_iff_degree_lt hh).mp hquot)⟩
      refine ⟨h', ?_⟩
      apply Subtype.ext
      exact hfh.symm
  · rintro ⟨h, rfl⟩
    exact dvd_mul_right g (h : F[X])

/-- 次数盒中固定非零 `g` 的倍数总数为 `q^(d-deg g)`，包括零倍式。 -/
theorem card_polynomialDvdFinset (g : F[X]) (hg : g ≠ 0) (d : ℕ) :
    (polynomialDvdFinset F g d).card = Fintype.card F ^ (d - g.natDegree) := by
  by_cases hdeg : g.natDegree < d
  · rw [polynomialDvdFinset_eq_image F g hg hdeg,
      Finset.card_image_of_injective _ (polynomialMulDegreeLT_injective F g hg hdeg)]
    simp only [Finset.card_univ]
    exact card_polynomialDegreeLT F (d - g.natDegree)
  · have hzero : ∀ f ∈ polynomialDvdFinset F g d, f = 0 := by
      intro f hf
      have hdvd : g ∣ (f : F[X]) := (Finset.mem_filter.mp hf).2
      obtain ⟨h, hfh⟩ := hdvd
      by_cases hh : h = 0
      · subst h
        apply Subtype.ext
        simp [hfh]
      · have hgh0 : g * h ≠ 0 := mul_ne_zero hg hh
        have hf0 : (f : F[X]) ≠ 0 := by rw [hfh]; exact hgh0
        have hfdeg : (f : F[X]).natDegree < d :=
          Polynomial.natDegree_lt_iff_degree_lt hf0 |>.mpr (Polynomial.mem_degreeLT.mp f.2)
        rw [hfh, Polynomial.natDegree_mul hg hh] at hfdeg
        omega
    have h0mem : (0 : Polynomial.degreeLT F d) ∈ polynomialDvdFinset F g d := by
      simp [polynomialDvdFinset]
    have heq : polynomialDvdFinset F g d = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨h0mem, hzero⟩
    rw [heq, Finset.card_singleton]
    have hsub : d - g.natDegree = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hdeg)
    rw [hsub, pow_zero]

/-- 大次数素位：只保留 `2degP<d`，此时 `P²` 可能整除盒内非零多项式。 -/
def polynomialActiveSquares (d : ℕ) (P : F[X]) : Prop :=
  P ≠ 0 ∧ 2 * P.natDegree < d

instance (d : ℕ) (P : F[X]) : Decidable (polynomialActiveSquares F d P) := by
  unfold polynomialActiveSquares
  infer_instance

/-- 单个 `P²` 坏点片就是该模数的全部倍数。 -/
def polynomialSquareBad (d : ℕ) (P : F[X]) :
    Finset (Polynomial.degreeLT F d) :=
  polynomialDvdFinset F (P ^ 2) d

theorem card_polynomialSquareBad (d : ℕ) {P : F[X]} (hP : P ≠ 0) :
    (polynomialSquareBad F d P).card = Fintype.card F ^ (d - 2 * P.natDegree) := by
  rw [polynomialSquareBad, card_polynomialDvdFinset F (P ^ 2) (pow_ne_zero 2 hP)]
  congr 1
  rw [Polynomial.natDegree_pow, Nat.mul_comm]

/-- 用通用并集接口估计一族素数平方坏点。 -/
theorem card_polynomialSquareBad_biUnion_le {ι : Type*} [DecidableEq ι]
    (d : ℕ) (s : Finset ι) (P : ι → F[X]) :
    (s.biUnion (fun i => polynomialSquareBad F d (P i))).card ≤
      ∑ i ∈ s, (polynomialSquareBad F d (P i)).card :=
  FormalDerivativeElementary.card_finset_biUnion_le_sum s
    (fun i => polynomialSquareBad F d (P i))

/-- 对活跃素位，归一化计数恰为 `q^{-2degP}`。 -/
theorem card_polynomialSquareBad_div_q_pow {P : F[X]}
    (hP : P ≠ 0) {d : ℕ} (hd : 2 * P.natDegree < d) :
    ((polynomialSquareBad F d P).card : ℝ) / (Fintype.card F : ℝ) ^ d =
      1 / (Fintype.card F : ℝ) ^ (2 * P.natDegree) := by
  let k := P.natDegree
  let e := d - 2 * k
  have hdEq : d = e + 2 * k := by omega
  rw [hdEq]
  have hcard : (polynomialSquareBad F (e + 2 * k) P).card = Fintype.card F ^ e := by
    rw [polynomialSquareBad, card_polynomialDvdFinset F (P ^ 2) (pow_ne_zero 2 hP),
      Polynomial.natDegree_pow]
    congr 2
    omega
  rw [hcard]
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  have hcast : ((Fintype.card F ^ e : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ e := by norm_cast
  change ((Fintype.card F ^ e : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (e + 2 * k) = _
  rw [hcast, pow_add]
  have hk : P.natDegree = k := rfl
  rw [hk]
  field_simp [hq]

/-- 次数恰为 `k` 的多项式，作为次数盒 `degreeLT(k+1)` 的像。 -/
def polynomialDegreeFinset (k : ℕ) : Finset F[X] :=
  ((Finset.univ : Finset (Polynomial.degreeLT F (k + 1))).filter
    (fun f : Polynomial.degreeLT F (k + 1) => (f : F[X]).natDegree = k)).image Subtype.val

theorem card_polynomialDegreeFinset_le (k : ℕ) :
    (polynomialDegreeFinset F k).card ≤ Fintype.card F ^ (k + 1) := by
  calc
    _ ≤ ((Finset.univ : Finset (Polynomial.degreeLT F (k + 1))).filter
        (fun f : Polynomial.degreeLT F (k + 1) => (f : F[X]).natDegree = k)).card := Finset.card_image_le
    _ ≤ Fintype.card (Polynomial.degreeLT F (k + 1)) := by
      simpa only [Finset.card_univ] using
        Finset.card_filter_le (Finset.univ : Finset (Polynomial.degreeLT F (k + 1)))
          (fun f : Polynomial.degreeLT F (k + 1) => (f : F[X]).natDegree = k)
    _ = Fintype.card F ^ (k + 1) := card_polynomialDegreeLT F (k + 1)

theorem natDegree_eq_of_mem_polynomialDegreeFinset {P : F[X]} {k : ℕ}
    (hP : P ∈ polynomialDegreeFinset F k) : P.natDegree = k := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hP
  exact (Finset.mem_filter.mp hf).2

/-- 次数截断窗口：`z<k` 且 `2k<d`。 -/
def polynomialDegreeWindow (z d : ℕ) : Finset ℕ :=
  (Finset.Ioc z (d / 2)).filter (fun k => 2 * k < d)

/-- 窗口内的不可约多项式。 -/
def polynomialLargePrimes (z d : ℕ) : Finset F[X] :=
  (polynomialDegreeWindow z d).biUnion (fun k =>
    (polynomialDegreeFinset F k).filter (Irreducible : F[X] → Prop))

/-- 这些素位的平方坏点并集。 -/
def polynomialLargeSquareBadUnion (z d : ℕ) :
    Finset (Polynomial.degreeLT F d) :=
  (polynomialLargePrimes F z d).biUnion (fun P => polynomialSquareBad F d P)

/-- 按次数分组的归一化并集上界；尚未对几何级数的无限尾和取极限。 -/
theorem card_polynomialLargeSquareBadUnion_div_le (z d : ℕ) :
    ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (Fintype.card F : ℝ) ^ d ≤
      ∑ k ∈ polynomialDegreeWindow z d,
        (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ k := by
  classical
  let K := polynomialDegreeWindow z d
  let Pk := fun k => (polynomialDegreeFinset F k).filter (Irreducible : F[X] → Prop)
  let U := fun k => (Pk k).biUnion (fun P => polynomialSquareBad F d P)
  have hU : polynomialLargeSquareBadUnion F z d = K.biUnion U := by
    exact Finset.biUnion_biUnion K Pk (fun P => polynomialSquareBad F d P)
  have hcard : (polynomialLargeSquareBadUnion F z d).card ≤
      ∑ k ∈ K, ∑ P ∈ Pk k, (polynomialSquareBad F d P).card := by
    rw [hU]
    exact (card_finset_biUnion_le_sum K U).trans
      (Finset.sum_le_sum fun k _hk => card_finset_biUnion_le_sum (Pk k)
        (fun P => polynomialSquareBad F d P))
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  have hqpos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hrealcard : ((polynomialLargeSquareBadUnion F z d).card : ℝ) ≤
      ∑ k ∈ K, ∑ P ∈ Pk k, ((polynomialSquareBad F d P).card : ℝ) := by
    exact_mod_cast hcard
  calc
    ((polynomialLargeSquareBadUnion F z d).card : ℝ) / (Fintype.card F : ℝ) ^ d ≤
        (∑ k ∈ K, ∑ P ∈ Pk k, ((polynomialSquareBad F d P).card : ℝ)) /
          (Fintype.card F : ℝ) ^ d := by
      gcongr
    _ = ∑ k ∈ K, ∑ P ∈ Pk k,
        (((polynomialSquareBad F d P).card : ℝ) / (Fintype.card F : ℝ) ^ d) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ k ∈ K, ((Pk k).card : ℝ) / (Fintype.card F : ℝ) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkwin := (Finset.mem_filter.mp hk).2
      simp only [div_eq_mul_inv, Finset.sum_mul]
      have hsum : ∑ P ∈ Pk k,
          (((polynomialSquareBad F d P).card : ℝ) / (Fintype.card F : ℝ) ^ d) =
          ∑ P ∈ Pk k, 1 / (Fintype.card F : ℝ) ^ (2 * k) := by
        apply Finset.sum_congr rfl
        intro P hP
        have hPk := Finset.mem_filter.mp hP
        have hPdeg := natDegree_eq_of_mem_polynomialDegreeFinset F hPk.1
        have hact : 2 * P.natDegree < d := by rwa [hPdeg]
        rw [card_polynomialSquareBad_div_q_pow F hPk.2.ne_zero hact, hPdeg]
      have hsum' : ∑ P ∈ Pk k,
          ((polynomialSquareBad F d P).card : ℝ) * ((Fintype.card F : ℝ) ^ d)⁻¹ =
          ∑ P ∈ Pk k, (1 : ℝ) * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ := by
        simpa only [div_eq_mul_inv, one_mul] using hsum
      rw [hsum', Finset.sum_const, nsmul_eq_mul]
      simp only [one_mul]
    _ ≤ ∑ k ∈ K, (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k _hk
      have hcardq : (Pk k).card ≤ Fintype.card F ^ (k + 1) :=
        (Finset.card_filter_le _ _).trans (card_polynomialDegreeFinset_le F k)
      have hreal : ((Pk k).card : ℝ) ≤ (Fintype.card F : ℝ) ^ (k + 1) := by
        exact_mod_cast hcardq
      have hden : 0 < (Fintype.card F : ℝ) ^ (2 * k) := pow_pos hqpos (2 * k)
      rw [div_le_div_iff₀ hden (pow_pos hqpos k)]
      rw [pow_succ] at hreal
      have hq2 : (Fintype.card F : ℝ) ^ (2 * k) = ((Fintype.card F : ℝ) ^ k) ^ 2 := by
        rw [pow_mul]
        ring_nf
      rw [hq2]
      nlinarith [pow_nonneg hqpos.le k]

end

end FormalDerivativeElementary
