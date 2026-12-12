import FormalDerivativeSzpiro.CommonIndex

/-! One integral multiplicative derivative on all three entries of a
primitive signed difference, with integral logarithmic readings on A,B. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference
open FreyPowers

private theorem separate {m b c : ℕ} (hb : m.Coprime b) (hc : m.Coprime c)
    (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D b = 0 ∧ D c = 0 ∧ D m = ↑(s.gcd fun p => coeff p m) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by intro a b; simp,rfl,rfl,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self _ _))
    have hz {t : ℕ} (h : m.Coprime t) : coeff p t = 0 := by
      have hn : ¬p ∣ t := fun h' => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd h')
      simp [coeff,Nat.factorization_eq_zero_of_not_dvd hn]
    obtain ⟨D,hD,hb',hc',hm⟩ := ih fun _ hq => hs (Finset.mem_insert_of_mem hq)
    let a := coeff p m
    let r := s.gcd fun q => coeff q m
    refine ⟨_,(coeff_leibniz hp).combine hD (a.gcdA r) (a.gcdB r),?_,?_,?_⟩
    · simp [hb',hz hb]
    · simp [hc',hz hc]
    · rw [hm,Finset.gcd_insert]
      change a.gcdA r * a + a.gcdB r * r = ↑(a.gcd r)
      rw [Nat.gcd_eq_gcd_ab]
      ring

private theorem index_reading {m b c : ℕ} (hb : m.Coprime b) (hc : m.Coprime c) :
    ∃ D : ℕ → ℤ, Leibniz D ∧ D b = 0 ∧ D c = 0 ∧ D m = (m:ℤ)*powerIndex m := by
  have hd : content m ∣ m * powerIndex m := by
    have h : (m.primeFactors.gcd fun p => m * m.factorization p) = m * powerIndex m := by
      simp [Finset.gcd_mul_left, powerIndex]
    rw [← h]
    apply Finset.dvd_gcd
    intro p hp
    rw [mul_comm,← coeff_mul_prime]
    exact dvd_mul_of_dvd_right (Finset.gcd_dvd hp) _
  obtain ⟨j,hj⟩ := hd
  obtain ⟨D,hD,hb',hc',hm⟩ := separate hb hc _ (Finset.Subset.refl _)
  change D m = (content m : ℤ) at hm
  refine ⟨_,hD.combine hD j 0,by simp [hb'],by simp [hc'],?_⟩
  simp only [hm,zero_mul,add_zero]
  rw [mul_comm,← Nat.cast_mul,← hj, Nat.cast_mul]

variable (T : PrimitiveDifference)

theorem coprime_entries :
    T.A.natAbs.Coprime T.B.natAbs ∧ T.A.natAbs.Coprime T.C.natAbs ∧
      T.B.natAbs.Coprime T.C.natAbs := by
  simp only [← Int.isCoprime_iff_nat_coprime]
  obtain ⟨a,b,h⟩ := T.cop
  rw [← T.rel]
  exact ⟨T.cop,⟨a+b,-b,by linear_combination h⟩,⟨a+b,a,by linear_combination h⟩⟩

def HasGap (z : ℤ) : Prop :=
  ∃ (D : ℕ → ℤ) (u v : ℤ), Leibniz D ∧
    D T.A.natAbs = T.A.natAbs * u ∧ D T.B.natAbs = T.B.natAbs * v ∧
    D T.C.natAbs = T.C.sign * (T.A*u - T.B*v) ∧ u-v = z

theorem gap_attained : T.HasGap ((T.commonIndex : ℤ) * content T.C.natAbs) := by
  obtain ⟨hab,hac,hbc⟩ := T.coprime_entries
  obtain ⟨D,hD,db,dc,da⟩ := index_reading hab hac
  obtain ⟨E,hE,ea,ec,eb⟩ := index_reading hab.symm hbc
  obtain ⟨F,hF,fa,fb,fc⟩ := separate hac.symm hbc.symm _ (Finset.Subset.refl _)
  change F T.C.natAbs = (content T.C.natAbs : ℤ) at fc
  let a := powerIndex T.A.natAbs
  let b := powerIndex T.B.natAbs
  let x := a.gcdA b
  let y := -(a.gcdB b)
  let g : ℤ := content T.C.natAbs
  let t := T.C.sign * (T.A*(a*x) - T.B*(b*y))
  refine ⟨_, (a:ℤ)*x*g, (b:ℤ)*y*g, (hD.combine hE x y).combine hF g t,?_,?_,?_,?_⟩
  · simp only [da,ea,fa,a]; ring
  · simp only [db,eb,fb,b]; ring
  · simp only [dc,ec,fc,t,g]; ring
  · change (a:ℤ)*x*g - (b:ℤ)*y*g = ↑(a.gcd b)*g
    rw [Nat.gcd_eq_gcd_ab]
    unfold x y
    ring

end FormalDerivative.Szpiro.PrimitiveDifference
