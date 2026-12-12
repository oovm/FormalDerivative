import FormalDerivativeSzpiro.TangentImage

/-! The least positive balanced reading at six is attained separately for
each exponent; its price is a quotient of two explicit gcds. -/
namespace FormalDerivative.Szpiro.FreyPowers

def scale (n : ℕ) := n * 6^(n-1)
def price (n : ℕ) := content (value n) / (content (value n)).gcd (scale n)

theorem value_coprime {n : ℕ} (hn : 0 < n) : (value n).Coprime 6 := by
  let g := (value n).gcd 6
  have hd : g ∣ 6^n := dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self _ hn.ne')
  have hv : g ∣ value n := Nat.gcd_dvd_left _ _
  have he : 6^n - value n = 1 := by
    have := value_pos hn
    unfold value at *
    omega
  exact Nat.eq_one_of_dvd_one (he ▸ Nat.dvd_sub hd hv)

theorem five_mem {n : ℕ} (hn : 0 < n) : 5 ∈ (value n).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨by decide,?_,(value_pos hn).ne'⟩
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 6))).mp
  simpa only [one_pow] using (show 1 ≡ 6 [MOD 5] by decide).pow n

theorem content_pos {n : ℕ} (hn : 0 < n) : 0 < content (value n) := by
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp (five_mem hn)
  have hpos := (hp.dvd_iff_one_le_factorization hne).mp hd
  have hm := Nat.le_of_dvd (value_pos hn) hd
  have hc : 0 < coeff 5 (value n) := Nat.mul_pos hpos (Nat.div_pos hm hp.pos)
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (five_mem hn)) hc

private theorem unit_reading {m : ℕ} (hm : m.Coprime 6) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = 1 ∧ D m = 0 := by
  have hz {p : ℕ} (hp : p.Prime) (hd : p ∣ 6) : coeff p m = 0 := by
    have h : ¬ p ∣ m := fun h => hp.not_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    simp [coeff,Nat.factorization_eq_zero_of_not_dvd h]
  refine ⟨_, (coeff_leibniz Nat.prime_two).combine (coeff_leibniz Nat.prime_three) 1 (-1),?_,?_⟩
  · have he : (6:ℕ).factorization = (2:ℕ).factorization + (3:ℕ).factorization :=
      Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)
    simp only [coeff,he,Finsupp.add_apply,Nat.prime_two.factorization,
      Nat.prime_three.factorization,Finsupp.single_apply]
    norm_num
  · simp [hz Nat.prime_two (by decide),hz Nat.prime_three (by decide)]

theorem Leibniz.power_scale {D : ℕ → ℤ} (hD : Leibniz D) {n : ℕ} (hn : 0 < n) :
    D (6^n) = (scale n : ℤ) * D 6 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hD.pow_succ]
  simp [scale]

theorem balanced_iff_content {n : ℕ} (hn : 0 < n) (d : ℤ) :
    (∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = d ∧ D (value n) = D (6^n)) ↔
      (content (value n) : ℤ) ∣ (scale n : ℤ) * d := by
  constructor
  · rintro ⟨D,hD,hd,hb⟩
    rw [← hd, ← hD.power_scale hn, ← hb]
    exact hD.content_dvd (value_pos hn).ne'
  · rintro ⟨k,hk⟩
    obtain ⟨D,hD,h6,hN⟩ := unit_reading (value_coprime hn)
    obtain ⟨E,hE,e6,eN⟩ := content_attained (value_coprime hn)
    have h := hD.combine hE d k
    refine ⟨_,h,by simp [h6,e6],?_⟩
    rw [h.power_scale hn]
    simp [h6,e6,hN,eN,hk,mul_comm]

theorem price_pos {n : ℕ} (hn : 0 < n) : 0 < price n :=
  Nat.div_pos (Nat.le_of_dvd (content_pos hn) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (content_pos hn))

theorem balanced_iff_price {n : ℕ} (hn : 0 < n) (d : ℤ) :
    (∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = d ∧ D (value n) = D (6^n)) ↔
      price n ∣ d.natAbs := by
  rw [balanced_iff_content hn, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  let g := (content (value n)).gcd (scale n)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (content_pos hn)
  have hx : g * price n = content (value n) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g * (scale n / g) = scale n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : (price n).Coprime (scale n / g) := Nat.coprime_div_gcd_div_gcd hg
  have he : content (value n) ∣ scale n * d.natAbs ↔
      price n ∣ (scale n / g) * d.natAbs := by
    symm
    rw [← Nat.mul_dvd_mul_iff_left hg, hx, ← mul_assoc, hy]
  exact he.trans ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem price_attained {n : ℕ} (hn : 0 < n) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = (price n : ℤ) ∧ D (value n) = D (6^n) :=
  (balanced_iff_price hn _).mpr (by simp)

theorem baseLoss_dvd_price {n : ℕ} (hn : 0 < n) : baseLoss n ∣ price n := by
  obtain ⟨D,hD,h6,hb⟩ := price_attained hn
  simpa only [h6,Int.natAbs_natCast] using hD.baseLoss_dvd hn hb

end FormalDerivative.Szpiro.FreyPowers
