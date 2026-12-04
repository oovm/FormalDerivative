import FormalDerivativeElementary.PrimeMultiplicity
import Mathlib.RingTheory.Polynomial.ContentIdeal

/-!
# 内容理想的逐素位重数与 Gauss 乘法律

对 Dedekind 环 `R` 的每个非零素理想 `P`，令 `v_P(I)` 为 `P` 在非零理想 `I` 的
唯一分解中的指数。若 `r = v_P(c(F))`、`s = v_P(c(G))`，则 `c(F)` 的所有系数都在
`P^r` 中，并且至少一个系数不在 `P^(r+1)` 中。取最早的这种系数下标 `i,j`，
乘积的 `i+j` 系数中只有 `(i,j)` 这一项不自动落入 `P^(r+s+1)`。因此该系数仍停在
`P^(r+s)` 层，得到 `v_P(c(FG)) = r+s`。

这里不需要把内容理想写成单个元素生成的理想，所以结论适用于任意数域的整数环。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Polynomial Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- 一个元素恰好落在素理想幂的第 `r` 层时，其主理想的 `P`-重数就是 `r`。 -/
theorem multiplicity_span_singleton_eq_of_mem_pow (v : HeightOneSpectrum R)
    {a : R} {r : ℕ} (ha : a ∈ v.asIdeal ^ r) (ha' : a ∉ v.asIdeal ^ (r + 1)) :
    multiplicity v.asIdeal (Ideal.span {a}) = r := by
  have ha0 : a ≠ 0 := by
    intro h
    exact ha' (h ▸ Ideal.zero_mem _)
  have hI : Ideal.span {a} ≠ ⊥ := by
    intro h
    exact ha0 (Ideal.span_singleton_eq_bot.mp h)
  have hfin := FiniteMultiplicity.of_prime_left v.prime hI
  apply hfin.multiplicity_eq_iff.mpr
  constructor
  · rwa [Ideal.dvd_span_singleton]
  · rwa [Ideal.dvd_span_singleton]

/-- 两个恰好在第 `r,s` 层的元素，其乘积不会进入第 `r+s+1` 层。 -/
theorem mul_not_mem_pow_succ_of_exact_multiplicities (v : HeightOneSpectrum R)
    {a b : R} {r s : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : multiplicity v.asIdeal (Ideal.span {a}) = r)
    (hb : multiplicity v.asIdeal (Ideal.span {b}) = s) :
    a * b ∉ v.asIdeal ^ (r + s + 1) := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hIab : Ideal.span {a * b} ≠ ⊥ := by
    intro h
    exact hab0 (Ideal.span_singleton_eq_bot.mp h)
  have hfin := FiniteMultiplicity.of_prime_left v.prime hIab
  have hprod : Ideal.span {a * b} = Ideal.span {a} * Ideal.span {b} :=
    (Ideal.span_singleton_mul_span_singleton a b).symm
  have hm : multiplicity v.asIdeal (Ideal.span {a * b}) = r + s := by
    rw [hprod, multiplicity_mul v.prime (by rwa [← hprod]), ha, hb]
  have hnot := (hfin.multiplicity_eq_iff.mp hm).2
  rwa [Ideal.dvd_span_singleton] at hnot

/-- 若内容理想不被 `P^(r+1)` 整除，则至少有一个系数不在该幂中；并可取最早下标。 -/
private theorem exists_first_coeff_not_mem_pow (v : HeightOneSpectrum R)
    (p : R[X]) (r : ℕ) (hnot : ¬v.asIdeal ^ (r + 1) ∣ p.contentIdeal) :
    ∃ i, p.coeff i ∉ v.asIdeal ^ (r + 1) ∧
      ∀ j < i, p.coeff j ∈ v.asIdeal ^ (r + 1) := by
  classical
  have hex : ∃ i, p.coeff i ∉ v.asIdeal ^ (r + 1) := by
    by_contra h
    push_neg at h
    apply hnot
    rw [Ideal.dvd_iff_le, p.contentIdeal_def, Ideal.span_le]
    rintro x hx
    rw [Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact h n
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  by_contra hj'
  exact Nat.find_min hex hj hj'

/-- 内容理想的每个系数都落在该内容理想所整除的素理想幂中。 -/
private theorem coeff_mem_pow_of_content_le (p : R[X]) {P : Ideal R}
    (h : p.contentIdeal ≤ P) (n : ℕ) : p.coeff n ∈ P :=
  h (p.coeff_mem_contentIdeal n)

/-- **E1 的逐素位核心。** 乘积内容理想在 `P` 中的重数等于两个因子的内容重数之和。 -/
theorem multiplicity_contentIdeal_mul (v : HeightOneSpectrum R)
    {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    multiplicity v.asIdeal ((p * q).contentIdeal) =
      multiplicity v.asIdeal p.contentIdeal + multiplicity v.asIdeal q.contentIdeal := by
  set r := multiplicity v.asIdeal p.contentIdeal with hr
  set s := multiplicity v.asIdeal q.contentIdeal with hs
  have hpI : p.contentIdeal ≠ ⊥ := by
    rwa [Ne, p.contentIdeal_eq_bot_iff]
  have hqI : q.contentIdeal ≠ ⊥ := by
    rwa [Ne, q.contentIdeal_eq_bot_iff]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hpqI : (p * q).contentIdeal ≠ ⊥ := by
    rwa [Ne, (p * q).contentIdeal_eq_bot_iff]
  have hfinP := FiniteMultiplicity.of_prime_left v.prime hpI
  have hfinQ := FiniteMultiplicity.of_prime_left v.prime hqI
  have hnotP : ¬v.asIdeal ^ (r + 1) ∣ p.contentIdeal :=
    hfinP.not_pow_dvd_of_multiplicity_lt (by rw [hr]; exact Nat.lt_succ_self r)
  have hnotQ : ¬v.asIdeal ^ (s + 1) ∣ q.contentIdeal :=
    hfinQ.not_pow_dvd_of_multiplicity_lt (by rw [hs]; exact Nat.lt_succ_self s)
  have hPc : p.contentIdeal ≤ v.asIdeal ^ r := by
    rw [← Ideal.dvd_iff_le]
    exact pow_multiplicity_dvd v.asIdeal p.contentIdeal
  have hQc : q.contentIdeal ≤ v.asIdeal ^ s := by
    rw [← Ideal.dvd_iff_le]
    exact pow_multiplicity_dvd v.asIdeal q.contentIdeal
  obtain ⟨i, hi, hi_min⟩ := exists_first_coeff_not_mem_pow v p r hnotP
  obtain ⟨j, hj, hj_min⟩ := exists_first_coeff_not_mem_pow v q s hnotQ
  have hi_r : p.coeff i ∈ v.asIdeal ^ r := coeff_mem_pow_of_content_le p hPc i
  have hj_s : q.coeff j ∈ v.asIdeal ^ s := coeff_mem_pow_of_content_le q hQc j
  have hmai := multiplicity_span_singleton_eq_of_mem_pow v hi_r hi
  have hmbj := multiplicity_span_singleton_eq_of_mem_pow v hj_s hj
  have hai0 : p.coeff i ≠ 0 := by
    intro h
    exact hi (h ▸ Ideal.zero_mem _)
  have hbj0 : q.coeff j ≠ 0 := by
    intro h
    exact hj (h ▸ Ideal.zero_mem _)
  have hspecial := mul_not_mem_pow_succ_of_exact_multiplicities v hai0 hbj0 hmai hmbj
  have hcontent_le : (p * q).contentIdeal ≤ v.asIdeal ^ (r + s) := by
    calc
      (p * q).contentIdeal ≤ p.contentIdeal * q.contentIdeal :=
        p.contentIdeal_mul_le_mul_contentIdeal q
      _ ≤ v.asIdeal ^ r * v.asIdeal ^ s := by
        apply Ideal.mul_le.mpr
        intro a ha b hb
        exact Ideal.mul_mem_mul (hPc ha) (hQc hb)
      _ = v.asIdeal ^ (r + s) := by rw [pow_add]
  have htarget_not : (p * q).coeff (i + j) ∉ v.asIdeal ^ (r + s + 1) := by
    classical
    let t := Finset.antidiagonal (i + j)
    let a : ℕ × ℕ := (i, j)
    have ha_mem : a ∈ t := by simp [t, a]
    have hsum := Finset.sum_erase_add t
      (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) ha_mem
    have hrest : ∑ x ∈ t.erase a, p.coeff x.1 * q.coeff x.2 ∈
        v.asIdeal ^ (r + s + 1) := by
      apply Ideal.sum_mem
      intro x hx
      have hx_ne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hx_mem : x ∈ t := (Finset.mem_erase.mp hx).2
      have hx_sum : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp hx_mem
      rcases lt_or_gt_of_ne (show x.1 ≠ i from fun h => by
        have hx2 : x.2 = j := by
          apply Nat.add_left_cancel (n := i)
          simpa [h] using hx_sum
        exact hx_ne (Prod.ext h hx2)) with hxi | hxi
      · have hx1 : p.coeff x.1 ∈ v.asIdeal ^ (r + 1) := hi_min x.1 hxi
        have hx2 : q.coeff x.2 ∈ v.asIdeal ^ s :=
          coeff_mem_pow_of_content_le q hQc x.2
        have hmul := Ideal.mul_mem_mul hx1 hx2
        rw [← pow_add] at hmul
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmul
      · have hlt : i + x.2 < i + j := by
          rw [← hx_sum]
          exact Nat.add_lt_add_right hxi x.2
        have hx2_lt : x.2 < j := Nat.add_lt_add_iff_left.mp hlt
        have hx1 : p.coeff x.1 ∈ v.asIdeal ^ r :=
          coeff_mem_pow_of_content_le p hPc x.1
        have hx2 : q.coeff x.2 ∈ v.asIdeal ^ (s + 1) := hj_min x.2 hx2_lt
        have hmul := Ideal.mul_mem_mul hx1 hx2
        rw [← pow_add] at hmul
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmul
    have hcoeff : (p * q).coeff (i + j) =
        p.coeff i * q.coeff j + ∑ x ∈ t.erase a, p.coeff x.1 * q.coeff x.2 := by
      rw [Polynomial.coeff_mul]
      exact hsum.symm.trans (add_comm _ _)
    intro hmem
    rw [hcoeff] at hmem
    have hspecial_mem := (Ideal.add_mem_iff_left _ hrest).mp hmem
    exact hspecial hspecial_mem
  have hnot_content : ¬v.asIdeal ^ (r + s + 1) ∣ (p * q).contentIdeal := by
    intro hdiv
    have hle : (p * q).contentIdeal ≤ v.asIdeal ^ (r + s + 1) :=
      Ideal.dvd_iff_le.mp hdiv
    exact htarget_not (coeff_mem_pow_of_content_le (p * q) hle (i + j))
  have hfinPQ := FiniteMultiplicity.of_prime_left v.prime hpqI
  apply hfinPQ.multiplicity_eq_iff.mpr
  constructor
  · rw [Ideal.dvd_iff_le]
    exact hcontent_le
  · simpa [hr, hs, Nat.add_assoc] using hnot_content

/-- E1 的导数读数：乘积内容理想的权重等于两个内容权重之和。 -/
theorem primeIdealWeight_contentIdeal_mul (v : HeightOneSpectrum R)
    {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    primeIdealWeight v ((p * q).contentIdeal) =
      primeIdealWeight v p.contentIdeal + primeIdealWeight v q.contentIdeal := by
  unfold primeIdealWeight
  exact_mod_cast multiplicity_contentIdeal_mul v hp hq

/-- **E1：任意 Dedekind 环上的内容理想 Gauss 乘法律。** -/
theorem contentIdeal_mul_eq_mul (p q : R[X]) :
    (p * q).contentIdeal = p.contentIdeal * q.contentIdeal := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hpI : p.contentIdeal ≠ ⊥ := by rwa [Ne, p.contentIdeal_eq_bot_iff]
  have hqI : q.contentIdeal ≠ ⊥ := by rwa [Ne, q.contentIdeal_eq_bot_iff]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hpqI : (p * q).contentIdeal ≠ ⊥ := by
    rwa [Ne, (p * q).contentIdeal_eq_bot_iff]
  have hfactor := Ideal.finprod_heightOneSpectrum_pow_multiplicity hpqI
  have hproduct := Ideal.finprod_heightOneSpectrum_pow_multiplicity (mul_ne_zero hpI hqI)
  have heq : p.contentIdeal * q.contentIdeal = (p * q).contentIdeal := by
    calc
      p.contentIdeal * q.contentIdeal =
          ∏ᶠ v : HeightOneSpectrum R,
            v.asIdeal ^ multiplicity v.asIdeal (p.contentIdeal * q.contentIdeal) :=
        hproduct.symm
      _ = ∏ᶠ v : HeightOneSpectrum R,
            v.asIdeal ^ multiplicity v.asIdeal ((p * q).contentIdeal) := by
        apply finprod_congr
        intro v
        have hmul : multiplicity v.asIdeal (p.contentIdeal * q.contentIdeal) =
            multiplicity v.asIdeal p.contentIdeal + multiplicity v.asIdeal q.contentIdeal :=
          multiplicity_mul v.prime
            (FiniteMultiplicity.of_prime_left v.prime (mul_ne_zero hpI hqI))
        rw [hmul, multiplicity_contentIdeal_mul v hp hq]
      _ = (p * q).contentIdeal := hfactor
  exact le_antisymm (p.contentIdeal_mul_le_mul_contentIdeal q) (le_of_eq heq)
