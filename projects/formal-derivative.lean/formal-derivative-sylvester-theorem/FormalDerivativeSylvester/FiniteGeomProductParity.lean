import FormalDerivativeSylvester.NatGeomSumParity

/-!
# 有限个奇数底数几何和的乘积奇偶

设 `∏ i∈s, S(q_i,a_i) ≡ 2 (mod 4)`，且每个 `q_i` 都是奇数。
每个奇数 `a_i` 让 `S(q_i,a_i)` 为偶数，偶数 `a_i` 让它为奇数。
因此乘积中恰有一个奇数指数；对应局部和必须模四为二，其余指数均为偶。
这个结论可用于整数因子分解，也可用于理想范数除数和的有限 Euler 乘积。
-/

namespace FormalDerivativeSylvester

open Finset

noncomputable section

/-- 奇数指数的几何和为偶数，偶数指数的几何和为奇数。 -/
theorem natGeomSum_even_iff_odd_index {q a : ℕ} (hq : q % 2 = 1) :
    natGeomSum q a % 2 = 0 ↔ Odd a := by
  rw [natGeomSum_mod_two_of_odd hq]
  constructor
  · intro h
    by_contra hno
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
    rw [hk] at h
    omega
  · rintro ⟨k, rfl⟩
    omega

private theorem prod_mod_two_eq_one_of_all_odd
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i % 2 = 1) : (∏ i ∈ s, f i) % 2 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Nat.mul_mod,
      h i (Finset.mem_insert_self i s),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

/-- 两个不同位置的偶数局部和使整个乘积被四整除。 -/
private theorem four_dvd_prod_of_two_even_factors
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hei : 2 ∣ f i) (hej : 2 ∣ f j) : 4 ∣ ∏ k ∈ s, f k := by
  have hprodI : ∏ k ∈ s, f k = f i * ∏ k ∈ s.erase i, f k := by
    rw [Finset.mul_prod_erase s f hi]
  have hjErase : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hprodJ : ∏ k ∈ s.erase i, f k = f j * ∏ k ∈ (s.erase i).erase j, f k := by
    rw [Finset.mul_prod_erase (s.erase i) f hjErase]
  rw [hprodI, hprodJ]
  obtain ⟨u, hu⟩ := hei
  obtain ⟨v, hv⟩ := hej
  refine ⟨u * v * ∏ k ∈ (s.erase i).erase j, f k, ?_⟩
  rw [hu, hv]
  ring

/-- **有限 Euler 乘积的唯一奇指数。** -/
theorem unique_odd_index_of_prod_natGeomSum_mod_four_two
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (q a : ι → ℕ)
    (hq : ∀ i ∈ s, q i % 2 = 1)
    (hprod : (∏ i ∈ s, natGeomSum (q i) (a i)) % 4 = 2) :
    ∃ i ∈ s, Odd (a i) ∧ natGeomSum (q i) (a i) % 4 = 2 ∧
      ∀ j ∈ s, j ≠ i → Even (a j) := by
  have hprod2 : (∏ i ∈ s, natGeomSum (q i) (a i)) % 2 = 0 := by omega
  have hexists : ∃ i ∈ s, Odd (a i) := by
    by_contra hno
    push_neg at hno
    have hallodd : ∀ i ∈ s, natGeomSum (q i) (a i) % 2 = 1 := by
      intro i hi
      have heven : Even (a i) := hno i hi
      have hnotodd : ¬ Odd (a i) := by
        intro ho
        exact (Nat.not_odd_iff_even.mpr heven) ho
      have hmod := natGeomSum_mod_two_of_odd (hq i hi) (a i)
      rw [hmod]
      obtain ⟨k, hk⟩ := heven
      rw [hk]
      omega
    have := prod_mod_two_eq_one_of_all_odd s
      (fun i => natGeomSum (q i) (a i)) hallodd
    omega
  obtain ⟨i, hi, hiOdd⟩ := hexists
  have hunique : ∀ j ∈ s, j ≠ i → Even (a j) := by
    intro j hj hji
    by_contra hno
    have hjOdd : Odd (a j) := Nat.not_even_iff_odd.mp hno
    have hi2 : 2 ∣ natGeomSum (q i) (a i) := by
      have := (natGeomSum_even_iff_odd_index (hq i hi)).mpr hiOdd
      omega
    have hj2 : 2 ∣ natGeomSum (q j) (a j) := by
      have := (natGeomSum_even_iff_odd_index (hq j hj)).mpr hjOdd
      omega
    have h4 := four_dvd_prod_of_two_even_factors s
      (fun k => natGeomSum (q k) (a k)) hi hj hji.symm hi2 hj2
    have hzero : (∏ k ∈ s, natGeomSum (q k) (a k)) % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd h4
    omega
  have hiEven : natGeomSum (q i) (a i) % 2 = 0 :=
    (natGeomSum_even_iff_odd_index (hq i hi)).mpr hiOdd
  have hiNot4 : ¬ 4 ∣ natGeomSum (q i) (a i) := by
    intro h4i
    have h4prod : 4 ∣ ∏ k ∈ s, natGeomSum (q k) (a k) :=
      dvd_trans h4i (Finset.dvd_prod_of_mem (fun k => natGeomSum (q k) (a k)) hi)
    have hzero := Nat.mod_eq_zero_of_dvd h4prod
    omega
  have hiMod4 : natGeomSum (q i) (a i) % 4 = 2 := by omega
  exact ⟨i, hi, hiOdd, hiMod4, hunique⟩

end

end FormalDerivativeSylvester
