import FormalDerivativeSzpiro.IntegralTangent

/-! On a number prime to six the attainable derivatives form an explicit
ideal of the integers, even when the derivative must vanish at six. -/
namespace FormalDerivative.Szpiro.FreyPowers

def coeff (p m : ℕ) : ℕ := m.factorization p * (m / p)
def content (m : ℕ) : ℕ := m.primeFactors.gcd (fun p => coeff p m)

theorem coeff_mul_prime (p m : ℕ) : p * coeff p m = m.factorization p * m := by
  by_cases h : p ∣ m
  · rw [coeff, mul_left_comm, Nat.mul_div_cancel' h]
  · simp [coeff, Nat.factorization_eq_zero_of_not_dvd h]

theorem coeff_leibniz {p : ℕ} (hp : p.Prime) : Leibniz (fun m => (coeff p m : ℤ)) := by
  intro a b
  by_cases ha : a = 0
  · simp [ha,coeff]
  by_cases hb : b = 0
  · simp [hb,coeff]
  have he : coeff p (a*b) = a * coeff p b + b * coeff p a := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [coeff_mul_prime, mul_add, mul_left_comm p a, mul_left_comm p b,
      coeff_mul_prime, coeff_mul_prime, Nat.factorization_mul ha hb, Finsupp.add_apply]
    ring
  dsimp only
  exact_mod_cast he

theorem Leibniz.combine {D E : ℕ → ℤ} (hD : Leibniz D) (hE : Leibniz E) (u v : ℤ) :
    Leibniz (fun m => u * D m + v * E m) := by
  intro a b
  dsimp only
  rw [hD,hE]
  ring

private theorem agree {D E : ℕ → ℤ} (hD : Leibniz D) (hE : Leibniz E) (m : ℕ)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → D p = E p) : D m = E m := by
  induction m using Nat.recOnMul with
  | zero =>
    have ha := hD 0 0
    have hb := hE 0 0
    simp at ha hb
    exact ha.trans hb.symm
  | one =>
    have ha := hD 1 1
    have hb := hE 1 1
    simp at ha hb
    omega
  | prime p h => exact hp p h dvd_rfl
  | mul a b ha hb =>
    rw [hD, hE, ha (fun p h hd => hp p h (dvd_mul_of_dvd_left hd _)),
      hb (fun p h hd => hp p h (dvd_mul_of_dvd_right hd _))]

theorem Leibniz.expand {D : ℕ → ℤ} (hD : Leibniz D) {m : ℕ} (hm : m ≠ 0) :
    D m = ∑ p ∈ m.primeFactors, (coeff p m : ℤ) * D p := by
  let E := fun a : ℕ => ∑ p ∈ m.primeFactors, (coeff p a : ℤ) * D p
  have hE : Leibniz E := by
    intro a b
    unfold E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hc := coeff_leibniz (Nat.prime_of_mem_primeFactors hp) a b
    dsimp only at hc
    rw [hc]
    ring
  apply agree hD hE
  intro p hp hd
  unfold E
  rw [Finset.sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩)]
  · simp [coeff,hp.factorization_self,Nat.div_self hp.pos]
  · intro q _ hq
    simp [coeff,hp.factorization,Ne.symm hq]

theorem Leibniz.content_dvd {D : ℕ → ℤ} (hD : Leibniz D) {m : ℕ} (hm : m ≠ 0) :
    (content m : ℤ) ∣ D m := by
  rw [hD.expand hm]
  exact Finset.dvd_sum fun _ hp => dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hp)) _

private theorem realize_gcd (m : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬p ∣ 6) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = 0 ∧ D m = ↑(s.gcd fun p => coeff p m) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by intro a b; simp,rfl,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨hp,h6⟩ := hs p (Finset.mem_insert_self _ _)
    obtain ⟨D,hD,h0,hm⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let a := coeff p m
    let b := s.gcd fun q => coeff q m
    refine ⟨_,(coeff_leibniz hp).combine hD (a.gcdA b) (a.gcdB b),?_,?_⟩
    · simp [h0,coeff,Nat.factorization_eq_zero_of_not_dvd h6]
    · rw [hm,Finset.gcd_insert]
      change a.gcdA b * a + a.gcdB b * b = ↑(a.gcd b)
      rw [Nat.gcd_eq_gcd_ab]
      ring

theorem content_attained {m : ℕ} (hm : m.Coprime 6) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D 6 = 0 ∧ D m = (content m : ℤ) := by
  apply realize_gcd
  intro p hp
  obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨h,fun h6 => h.not_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd hd h6)⟩

end FormalDerivative.Szpiro.FreyPowers
