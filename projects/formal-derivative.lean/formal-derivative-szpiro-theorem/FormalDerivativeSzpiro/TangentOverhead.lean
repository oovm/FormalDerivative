import FormalDerivativeSzpiro.TangentCost

/-! The extra factors in the balanced derivative are supported on primes
dividing their own multiplicity, plus the multiplicity of the fixed prime five. -/
namespace FormalDerivative.Szpiro.FreyPowers

def restored (n : ℕ) : ℕ :=
  ∏ p ∈ (value n).primeFactors with p ∣ (value n).factorization p, p

theorem restored_pos (n : ℕ) : 0 < restored n :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos

theorem restored_order (n p : ℕ) :
    (restored n).factorization p =
      if p ∈ (value n).primeFactors ∧ p ∣ (value n).factorization p then 1 else 0 := by
  unfold restored
  rw [Nat.factorization_prod_apply fun q h =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).ne_zero]
  rw [Finset.sum_congr rfl (g := fun q => if p = q then 1 else 0)
    (fun q h => by rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).factorization,
      Finsupp.single_apply]; simp [eq_comm])]
  simp

private theorem content_local {n p : ℕ} (h : p ∈ (value n).primeFactors) :
    p * content (value n) ∣ (value n).factorization p * value n := by
  rw [← coeff_mul_prime]
  exact Nat.mul_dvd_mul_left _ (Finset.gcd_dvd h)

theorem five_order_pos {n : ℕ} (hn : 0 < n) : 0 < (value n).factorization 5 :=
  let ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp (five_mem hn)
  (hp.dvd_iff_one_le_factorization hne).mp hd

theorem content_upper {n : ℕ} (hn : 0 < n) :
    radical n * content (value n) ∣ value n * restored n * (value n).factorization 5 := by
  have hr := radical_pos n
  have hc := content_pos hn
  have hv := value_pos hn
  have hj := restored_pos n
  have hf := five_order_pos hn
  have h5 : content (value n) ∣ (value n).factorization 5 * value n :=
    dvd_trans (dvd_mul_left _ 5) (content_local (five_mem hn))
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have hbase := (Nat.factorization_le_iff_dvd hc.ne' (by positivity)).mpr h5 p
  rw [Nat.factorization_mul hf.ne' hv.ne',Finsupp.add_apply] at hbase
  rw [Nat.factorization_mul hr.ne' hc.ne', Nat.factorization_mul (by positivity) hf.ne',
    Nat.factorization_mul hv.ne' hj.ne', Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply,restored_order]
  have hrad : (radical n).factorization p =
      if (value n).factorization p = 0 then 0 else 1 := by
    simpa [absRad,radical] using absRad_order (value n : ℤ) p
  rw [hrad]
  by_cases hp : p ∈ (value n).primeFactors
  · obtain ⟨hprime,hd,hne⟩ := Nat.mem_primeFactors.mp hp
    have he := (hprime.dvd_iff_one_le_factorization hne).mp hd
    by_cases h : p ∣ (value n).factorization p
    · simp only [hp,h,and_self,ite_true]
      split_ifs <;> omega
    · have hs := (Nat.factorization_le_iff_dvd (Nat.mul_pos hprime.pos hc).ne'
        (Nat.mul_pos he hv).ne').mpr (content_local hp) p
      rw [Nat.factorization_mul hprime.ne_zero hc.ne',Nat.factorization_mul (by omega) hv.ne',
        Finsupp.add_apply,Finsupp.add_apply,hprime.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h] at hs
      split_ifs <;> omega
  · have hz : (value n).factorization p = 0 := by
      rwa [← Nat.support_factorization,Finsupp.notMem_support_iff] at hp
    rw [ite_eq_left hz]
    omega

theorem price_upper {n : ℕ} (hn : 0 < n) :
    price n ∣ baseLoss n * restored n * (value n).factorization 5 := by
  have h := content_upper hn
  conv_rhs at h =>
    lhs
    lhs
    rw [value_split hn]
  rw [mul_assoc (radical n), mul_assoc (radical n), mul_assoc (radical n)] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left (radical_pos n) h
  let d := baseLoss n * restored n * (value n).factorization 5
  have hs : exponentPart n ∣ scale n := dvd_mul_of_dvd_left (exponentPart_dvd hn) _
  have hmul : content (value n) ∣ scale n * d := by
    apply dvd_trans hd
    simpa only [d, mul_assoc] using Nat.mul_dvd_mul hs (dvd_refl d)
  have hex := (balanced_iff_content hn (d:ℤ)).mpr (by exact_mod_cast hmul)
  simpa only [Int.natAbs_natCast] using (balanced_iff_price hn _).mp hex

end FormalDerivative.Szpiro.FreyPowers
