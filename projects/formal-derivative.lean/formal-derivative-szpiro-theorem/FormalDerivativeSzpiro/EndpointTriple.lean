import FormalDerivativeSzpiro.FactorBudget

/-! The homogeneous degree-six identity with two fixed prime supports. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem homogeneous (x y : ℤ) :
    (x^2+14*x*y+y^2)^3 - ((x+y)*(x^2-34*x*y+y^2))^2 = 108*x*y*(x-y)^4 := by
  ring

theorem primitive {x y : ℤ} (hxy : IsCoprime x y) (hx : 2 ∣ x) (hy : 3 ∣ y) :
    let u := x^2+14*x*y+y^2
    let v := (x+y)*(x^2-34*x*y+y^2)
    IsCoprime (u^3) (v^2) ∧ x-y ≠ 0 := by
  let u := x^2+14*x*y+y^2
  have hux : IsCoprime u x := by
    rw [show u = y^2+x*(x+14*y) by unfold u; ring]
    exact hxy.symm.pow_left.add_mul_left_left _
  have huy : IsCoprime u y := by
    rw [show u = x^2+y*(14*x+y) by unfold u; ring]
    exact hxy.pow_left.add_mul_left_left _
  have hu2 := hux.of_isCoprime_of_dvd_right hx
  have hu3 := huy.of_isCoprime_of_dvd_right hy
  have hu108 : IsCoprime u 108 := by
    rw [show (108:ℤ) = 2^2*3^3 by norm_num]
    exact hu2.pow_right.mul_right hu3.pow_right
  have hyd : IsCoprime y (x-y) := by
    rw [show x-y = x+y*(-1) by ring]
    exact hxy.symm.add_mul_left_right _
  have hxd : IsCoprime x (x-y) := by
    rw [show x-y = -y+x*1 by ring]
    exact hxy.neg_right.add_mul_left_right _
  have h2d : IsCoprime 2 (x-y) := (hxd.symm.of_isCoprime_of_dvd_right hx).symm
  have hud : IsCoprime u (x-y) := by
    rw [show u = 2^4*y^2+(x-y)*(x+15*y) by unfold u; ring]
    exact (h2d.pow_left.mul_left hyd.pow_left).add_mul_left_left _
  have hD : IsCoprime (u^3) (108*x*y*(x-y)^4) :=
    (((hu108.mul_right hux).mul_right huy).mul_right hud.pow_right).pow_left
  rw [← homogeneous] at hD
  obtain ⟨a,b,h⟩ := hD
  refine ⟨⟨a+b,-b,?_⟩,?_⟩
  · unfold u at h
    linear_combination h
  · intro he
    rw [he,Int.isCoprime_iff_nat_coprime] at h2d
    norm_num at h2d

theorem support_le {n m d : ℕ} (hd : 0 < d) {C : ℤ}
    (he : C.natAbs = 108*2^n*3^m*d^4) : absRad C ≤ 6*d := by
  have h6 : 6 ∣ 6*d := dvd_mul_right _ _
  have h : C.natAbs ∣ (6*d)^(3+n+m+4) := by
    rw [he,pow_add,pow_add,pow_add]
    have ha : 108 ∣ (6*d)^3 := dvd_trans (by decide : 108 ∣ 6^3) (pow_dvd_pow_of_dvd h6 _)
    have hb : 2^n ∣ (6*d)^n := pow_dvd_pow_of_dvd (dvd_trans (by decide) h6) _
    have hc : 3^m ∣ (6*d)^m := pow_dvd_pow_of_dvd (dvd_trans (by decide) h6) _
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ha hb) hc)
      (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)
  have hs := Nat.primeFactors_mono h (by positivity)
  rw [Nat.primeFactors_pow _ (by omega)] at hs
  exact Nat.le_of_dvd (by positivity) ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
    (Nat.prod_primeFactors_dvd _))

theorem power_triple {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let d := ((2:ℤ)^n-3^m).natAbs
    0 < d ∧ ∃ (T : PrimitiveDifference) (u v : ℤ),
      T.A = u^3 ∧ T.B = v^2 ∧ T.C.natAbs = 108*2^n*3^m*d^4 ∧ absRad T.C ≤ 6*d := by
  let x : ℤ := 2^n
  let y : ℤ := 3^m
  let u := x^2+14*x*y+y^2
  let v := (x+y)*(x^2-34*x*y+y^2)
  let C := 108*x*y*(x-y)^4
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : IsCoprime x y := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [x,y,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide,
      show (3:ℤ).natAbs = 3 by decide] using
      Nat.coprime_pow_primes n m Nat.prime_two Nat.prime_three (by decide)
  obtain ⟨hab,hd⟩ := primitive hxy (dvd_pow_self _ hn.ne') (dvd_pow_self _ hm.ne')
  have hu : 1 < u := by unfold u; nlinarith
  have hv : v^2 ≠ 0 := by
    change IsCoprime (u^3) (v^2) at hab
    intro he
    rw [he,Int.isCoprime_iff_nat_coprime] at hab
    have hu' : 1 < u^3 := one_lt_pow₀ hu (by decide)
    simp at hab
    omega
  have hc : C ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hd)
  have he : C.natAbs = 108*2^n*3^m*(x-y).natAbs^4 := by
    simp [C,x,y,Int.natAbs_mul,Int.natAbs_pow]
  have hp := Int.natAbs_pos.mpr hd
  exact ⟨hp,⟨u^3,v^2,C,by positivity,hv,hc,hab,homogeneous x y⟩,u,v,rfl,rfl,he,
    support_le hp he⟩

end FormalDerivative.Szpiro.Endpoint
