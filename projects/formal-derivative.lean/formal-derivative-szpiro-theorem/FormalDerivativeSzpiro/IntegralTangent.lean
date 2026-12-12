import FormalDerivativeSzpiro.QuinticThreshold

/-! Local divisibility forced by a single balanced multiplicative derivative.
No global additivity, bound on weights, or chosen prime weights are assumed. -/
namespace FormalDerivative.Szpiro.FreyPowers

def Leibniz (D : ℕ → ℤ) : Prop :=
  ∀ a b : ℕ, D (a*b) = a * D b + b * D a

namespace Leibniz
variable {D : ℕ → ℤ} (hD : Leibniz D)
include hD

theorem pow_succ (a k : ℕ) :
    D (a^(k+1)) = (k+1 : ℤ) * (a:ℤ)^k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ a (k+1), hD, ih]
    push_cast
    ring

/-- A multiplicity divisible by p restores the last power of p normally
lost by differentiation. -/
theorem local_orders {a p e : ℕ} (he : 0 < e) (hd : p^e ∣ a) :
    (p:ℤ)^e ∣ p * D a ∧ (p ∣ e → (p:ℤ)^e ∣ D a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨b,rfl⟩ := hd
  rw [hD, hD.pow_succ]
  push_cast
  constructor
  · exact ⟨p * D b + b * (k+1 : ℤ) * D p, by rw [_root_.pow_succ]; ring⟩
  · rintro ⟨j,hj⟩
    have heq : (k+1 : ℤ) = p * (j:ℤ) := by exact_mod_cast hj
    rw [heq]
    exact ⟨D b + b * j * D p, by rw [_root_.pow_succ]; ring⟩

theorem order_at_base {n p : ℕ} (hn : 0 < n)
    (hb : D (value n) = D (6^n)) (hp : p ∈ (value n).primeFactors)
    (h₀ : D 6 ≠ 0) :
    let w := (value (p-1)).factorization p - 1
    w ≤ (D 6).natAbs.factorization p ∧
    (p ∣ (value n).factorization p → w+1 ≤ (D 6).natAbs.factorization p) := by
  have hs := order_split hn hp
  obtain ⟨hprime,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  have h6 : ¬ p ∣ 6 := by
    intro h
    have h1 : 1 ≡ 6^n [MOD p] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd
    exact hprime.not_dvd_one ((h1.dvd_iff (dvd_refl p)).mpr (dvd_pow h hn.ne'))
  have hf := Nat.factorization_eq_zero_of_not_dvd h6
  have hv := (hprime.dvd_iff_one_le_factorization hne).mp hd
  obtain ⟨h₁,h₂⟩ := hD.local_orders hv (Nat.ordProj_dvd (value n) p)
  rw [hb] at h₁ h₂
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hD.pow_succ, Nat.cast_ofNat] at h₁ h₂
  have hz := Int.natAbs_ne_zero.mpr h₀
  have hpow : ((k+1 : ℤ) * (6:ℤ)^k * D 6).natAbs = (k+1)*6^k*(D 6).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    norm_cast
  have hfac : ((k+1)*6^k*(D 6).natAbs).factorization p =
      k.succ.factorization p + (D 6).natAbs.factorization p := by
    rw [Nat.factorization_mul (by positivity) hz,
      Nat.factorization_mul (by omega) (by positivity), Nat.factorization_pow]
    simp [hf, Nat.succ_eq_add_one]
  have hp0 := hprime.ne_zero
  dsimp only
  constructor
  · apply Int.natAbs_dvd_natAbs.mpr at h₁
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, hpow,
      hprime.pow_dvd_iff_le_factorization (by positivity),
      Nat.factorization_mul hp0 (by positivity), Finsupp.add_apply, hfac,
      hprime.factorization_self] at h₁
    omega
  · intro ht
    have h := Int.natAbs_dvd_natAbs.mpr (h₂ ht)
    rw [Int.natAbs_pow, Int.natAbs_natCast, hpow,
      hprime.pow_dvd_iff_le_factorization (by positivity), hfac] at h
    omega

theorem baseLoss_dvd {n : ℕ} (hn : 0 < n)
    (hb : D (value n) = D (6^n)) : baseLoss n ∣ (D 6).natAbs := by
  by_cases h₀ : D 6 = 0
  · simp [h₀]
  apply (Nat.factorization_le_iff_dvd (baseLoss_pos n).ne' (Int.natAbs_ne_zero.mpr h₀)).mp
  intro p
  unfold baseLoss
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _
      (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr (s₂ := (value n).primeFactors)
    (g := fun q => if p = q then (value (q-1)).factorization q - 1 else 0) rfl
    (fun q hq => by rw [(Nat.prime_of_mem_primeFactors hq).factorization,
      Finsupp.single_apply]; simp [eq_comm])]
  by_cases hp : p ∈ (value n).primeFactors
  · simpa [hp] using (hD.order_at_base hn hb hp h₀).1
  · simp [hp]

end Leibniz
end FormalDerivative.Szpiro.FreyPowers
