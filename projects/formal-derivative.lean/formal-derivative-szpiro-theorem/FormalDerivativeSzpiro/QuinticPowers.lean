import FormalDerivativeSzpiro.BaseThreshold

/-! A second cubic-square difference on the same two finite divisors.
Its order at x = 1 is four, while the order at infinity drops to one. -/
namespace FormalDerivative.Szpiro.FreyPowers

theorem quintic_identity (x : ℤ) :
    (x^2+14*x+1)^3 - ((x+1)*(x^2-34*x+1))^2 = 108*x*(x-1)^4 := by
  ring

def OnQuintic (n : ℕ) (T : PrimitiveDifference) : Prop :=
  ∃ u v : ℤ, T.A = u^3 ∧ T.B = v^2 ∧ T.C.natAbs = 108*6^n*(value n)^4

theorem onQuintic_exists {n : ℕ} (hn : 0 < n) : ∃ T, OnQuintic n T := by
  let x : ℤ := (6:ℤ)^n
  let u := x^2+14*x+1
  let v := (x+1)*(x^2-34*x+1)
  have hx : 0 < x := by unfold x; positivity
  have hu : 0 < u := by unfold u; positivity
  have hd : (6:ℤ) ∣ x := dvd_pow_self _ hn.ne'
  have hv : v ≠ 0 := by
    apply mul_ne_zero (by positivity : x+1 ≠ 0)
    obtain ⟨k,hk⟩ := hd
    rw [show x^2-34*x+1 = 6*(k*(x-34))+1 by rw [hk]; ring]
    omega
  have hn' := value_pos hn
  have he : (value n : ℤ) = x-1 := by
    unfold value x
    rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    rfl
  have hrel : u^3-v^2 = ↑(108*6^n*(value n)^4 : ℕ) := by
    rw [show u^3-v^2 = _ from quintic_identity x]
    push_cast
    rw [he]
  have hc : IsCoprime (u^3) (↑(108*6^n*(value n)^4 : ℕ) : ℤ) := by
    have h₁ : IsCoprime u x := ⟨1,-(x+14),by unfold u; ring⟩
    have h₆ : IsCoprime u 6 := by
      obtain ⟨k,hk⟩ := hd
      exact ⟨1,-(x+14)*k,by unfold u; rw [hk]; ring⟩
    have h₂ : IsCoprime u 108 := by
      obtain ⟨a,b,h⟩ := (h₆.pow_right : IsCoprime u (6^3))
      exact ⟨a,2*b,by linear_combination h⟩
    have h₃ : IsCoprime u (x-1) := by
      obtain ⟨a,b,h⟩ := (h₆.pow_right : IsCoprime u (6^4))
      refine ⟨a+81*b,-81*b*(x+15),?_⟩
      unfold u at *
      linear_combination h
    push_cast
    rw [he]
    exact ((h₂.mul_right h₁).mul_right h₃.pow_right).pow_left
  have hab : IsCoprime (u^3) (v^2) := by
    rw [← hrel] at hc
    obtain ⟨a,b,h⟩ := hc
    exact ⟨a+b,-b,by linear_combination h⟩
  exact ⟨⟨u^3,v^2,↑(108*6^n*(value n)^4 : ℕ),by positivity,pow_ne_zero _ hv,
    by positivity,hab,hrel⟩,u,v,rfl,rfl,Int.natAbs_natCast _⟩

theorem OnQuintic.rad_eq {n : ℕ} {T : PrimitiveDifference} (ht : OnQuintic n T)
    (hn : 0 < n) : absRad T.C = 6 * radical n := by
  obtain ⟨_,_,_,_,hc⟩ := ht
  have hn' := value_pos hn
  have hj : Disjoint (6:ℕ).primeFactors (value n).primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h₁
    have h := dvd_trans hd (dvd_pow_self 6 hn.ne')
    have h' := (Nat.mem_primeFactors.mp h₂).2.1
    have he : 6^n - value n = 1 := by unfold value at *; omega
    exact hp.not_dvd_one (he ▸ Nat.dvd_sub h h')
  have h108 : (108:ℕ).primeFactors = (6:ℕ).primeFactors := by
    apply Finset.Subset.antisymm
    · rw [← Nat.primeFactors_pow 6 (by decide : 3 ≠ 0)]
      exact Nat.primeFactors_mono (by decide) (by decide)
    · exact Nat.primeFactors_mono (by decide) (by decide)
  have h6 : ∏ p ∈ (6:ℕ).primeFactors, p = 6 := by
    rw [show (6:ℕ) = 2*3 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    simp
  unfold absRad radical
  rw [hc, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by decide) (by positivity), Nat.primeFactors_pow _ hn.ne',
    Nat.primeFactors_pow _ (by decide : 4 ≠ 0),
    h108, Finset.union_idempotent, Finset.prod_union hj, h6]

theorem OnQuintic.size {n : ℕ} {T : PrimitiveDifference} (ht : OnQuintic n T)
    (hn : 0 < n) : value n ^ 5 ≤ T.C.natAbs ∧ T.C.natAbs ≤ 216 * value n ^ 5 := by
  obtain ⟨_,_,_,_,hc⟩ := ht
  have hv := value_pos hn
  have he : 6^n = value n + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm
  rw [hc, he, show value n ^ 5 = value n * value n ^ 4 by ring, ← mul_assoc 216]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

end FormalDerivative.Szpiro.FreyPowers
