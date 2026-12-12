import FormalDerivativeSzpiro.FirstOrder
import Mathlib.NumberTheory.Multiplicity

/-! Separate the loss from the power map's exponent from the loss
already present in the base at each prime. -/
namespace FormalDerivative.Szpiro.FreyPowers

def value (n : ℕ) : ℕ := 6^n-1
def radical (n : ℕ) : ℕ := ∏ p ∈ (value n).primeFactors, p
def exponentPart (n : ℕ) : ℕ :=
  ∏ p ∈ (value n).primeFactors, p ^ n.factorization p
def baseLoss (n : ℕ) : ℕ :=
  ∏ p ∈ (value n).primeFactors, p ^ ((value (p-1)).factorization p - 1)

theorem value_pos {n : ℕ} (hn : 0 < n) : 0 < value n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by decide))

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem exponentPart_pos (n : ℕ) : 0 < exponentPart n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem baseLoss_pos (n : ℕ) : 0 < baseLoss n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem prime_data {n p : ℕ} (hn : 0 < n) (h : p ∈ (value n).primeFactors) :
    p.Prime ∧ ¬p ∣ 6 ∧ p ∣ value (p-1) := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have h6 : ¬p ∣ 6 := by
    intro he
    have h1 : 1 ≡ 6^n [MOD p] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd
    exact hp.not_dvd_one ((h1.dvd_iff (dvd_refl p)).mpr (dvd_pow he hn.ne'))
  exact ⟨hp,h6,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h6).symm).symm⟩

theorem order_split {n p : ℕ} (hn : 0 < n) (h : p ∈ (value n).primeFactors) :
    (value n).factorization p = 1 + n.factorization p +
      ((value (p-1)).factorization p - 1) := by
  obtain ⟨hp,h6,hF⟩ := prime_data hn h
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp1 := hp.one_lt
  have hp0 : 0 < p-1 := by omega
  have hodd := hp.odd_of_ne_two (fun he => h6 (he ▸ (by decide : 2 ∣ 6)))
  have step (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hd : p ∣ value i) :
      (value (i*j)).factorization p = (value i).factorization p + j.factorization p := by
    simp only [value, Nat.factorization_def _ hp, pow_mul]
    simpa only [one_pow] using Nat.multiplicity_pow_sub_pow hodd
      (Nat.one_lt_pow hi.ne' (by decide : 1 < 6)) hd
      (fun hdiv => h6 (hp.dvd_of_dvd_pow hdiv)) hj.ne'
  have h₁ := step n (p-1) hn hp0 (Nat.mem_primeFactors.mp h).2.1
  have h₂ := step (p-1) n hp0 hn hF
  have hzero := Nat.factorization_eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt hp0 (show p-1 < p by omega))
  have hpos := (hp.dvd_iff_one_le_factorization (value_pos hp0).ne').mp hF
  rw [Nat.mul_comm n (p-1)] at h₁
  omega

theorem exponentPart_dvd {n : ℕ} (hn : 0 < n) : exponentPart n ∣ n := by
  have hs : exponentPart n = ∏ p ∈ (value n).primeFactors ∩ n.primeFactors,
      p ^ n.factorization p := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have he : p ∉ n.primeFactors := fun he => hnot (Finset.mem_inter.mpr ⟨hp,he⟩)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at he
    rw [he, pow_zero]
  rw [hs]
  exact (Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun p => p ^ n.factorization p)
    Finset.inter_subset_right).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn.ne').symm)

theorem value_split {n : ℕ} (hn : 0 < n) :
    value n = radical n * exponentPart n * baseLoss n := by
  unfold radical exponentPart baseLoss
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization (value_pos hn).ne').trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [order_split hn hp, pow_add, pow_add, pow_one]

end FormalDerivative.Szpiro.FreyPowers
