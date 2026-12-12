import FormalDerivativeSzpiro.RationalProfile
import FormalDerivativeSzpiro.Elliptic

/-! Extremality inside a rational j-fibre, measured on actual minimal equations. -/
namespace FormalDerivative.Szpiro

open WeierstrassCurve
open scoped WithZero

private theorem short_fibre (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A B C : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (h : A - B = C)
    (hj : E.j / 1728 = (A : ℚ) / C) :
    ∃ (T : VariableChange ℚ) (u v w : ℚ), T • E = mordellModel u v ∧
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u^3 - v^2 = w ∧
      u^3*C = A*w ∧ v^2*C = B*w := by
  obtain ⟨T,u,v,he⟩ := short_equation E (by norm_num)
  have hn := (T • E).isUnit_Δ.ne_zero
  rw [he, mordellModel_discriminant] at hn
  have hw := right_ne_zero_of_mul hn
  have ht : (T • E).j = E.j := by rw [variableChange_j]
  have hz : u^3 / (u^3-v^2) = (A : ℚ) / C := by
    rw [← hj, ← ht, j_eq, he, mordellModel_discriminant, mordellModel_c₄]
    field_simp
    ring
  have hu := (div_eq_div_iff hw (by exact_mod_cast hc : (C : ℚ) ≠ 0)).mp hz
  have h' : (A : ℚ) - B = C := by exact_mod_cast h
  have hv : v^2*C = B*(u^3-v^2) := by
    linear_combination hu + (u^3-v^2) * h'
  refine ⟨T,u,v,_,he,?_,?_,hw,rfl,hu,hv⟩
  · intro h0
    exact mul_ne_zero (by exact_mod_cast ha : (A : ℚ) ≠ 0) hw (hu.symm.trans (by simp [h0]))
  · intro h0
    exact mul_ne_zero (by exact_mod_cast hb : (B : ℚ) ≠ 0) hw (hv.symm.trans (by simp [h0]))

private theorem order_cross {p : ℕ} (hp : p.Prime) {X C : ℤ} {u w : ℚ}
    (hx : X ≠ 0) (hc : C ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (k : ℕ) (he : u^k*C = X*w) :
    let ord := fun z => -WithZero.log ((rationalPlace hp).valuation ℚ z)
    k * ord u + intOrder p C = intOrder p X + ord w := by
  let V := (rationalPlace hp).valuation ℚ
  have hh := congrArg V he
  have ho (z : ℚ) (hz : z ≠ 0) : V z = WithZero.exp (WithZero.log (V z)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff V).mpr hz)).symm
  rw [map_mul, map_mul, map_pow, rational_valuation_int hp hx, rational_valuation_int hp hc,
    ho u hu, ho w hw, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    WithZero.exp_inj, nsmul_eq_mul] at hh
  change (k : ℤ) * -WithZero.log (V u) + intOrder p C = intOrder p X + -WithZero.log (V w)
  linear_combination -hh

/-- The same additive triple bounds every curve with this j, at every tame prime.
The two inequalities suffice for every real slope at least six. -/
theorem rational_profile_dominates {A B C : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hAB : IsCoprime A B) (h : A-B=C)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j / 1728 = (A : ℚ) / C)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    let a := intOrder p A
    let b := intOrder p B
    let c := intOrder p C
    ∃ d f, RealizedAt (rationalPlace hp) E d f ∧
      profileCharge a b c ≤ f ∧ d - (c + profileShift a b) ≤ 6 * (f - profileCharge a b c) := by
  obtain ⟨T,u,v,w,he,hu,hv,hw,hr,hU,hV⟩ := short_fibre E ha hb hc h hj
  let ord := fun z => -WithZero.log ((rationalPlace hp).valuation ℚ z)
  let a := intOrder p A
  let b := intOrder p B
  let c := intOrder p C
  have eU : 3 * ord u + c = a + ord w := by
    simpa only [Nat.cast_ofNat] using order_cross hp ha hc hu hw 3 hU
  have eV : 2 * ord v + c = b + ord w := by
    simpa only [Nat.cast_ofNat] using order_cross hp hb hc hv hw 2 hV
  have hab : primitiveOrders a b c := primitive_integer_orders hp hAB h
  have hor := hab.2.2.2.1
  have ha0 := hab.1
  have hb0 := hab.2.1
  let m := min (3 * ord u) (2 * ord v)
  let r := m - 12 * (m / 12)
  have hm : ord w = c + m := by unfold m; omega
  have hm0 : 0 ≤ r := by unfold r; omega
  have hm12 : r < 12 := by unfold r; omega
  have h3 : (a + r) % 3 = 0 := by unfold r; omega
  have h2 : (b + r) % 2 = 0 := by unfold r; omega
  have hh := minimal_at_place_of_unit (rationalPlace hp) (rational_twelve_unit hp h5)
    hu hv hw hr
  have ht : RealizedAt (rationalPlace hp) E (c+r) (orderCharge (c+r) r) := by
    rw [← realize_change E T, he, show c+r = ord w - 12*(m/12) by unfold r; omega]
    exact hh
  obtain ⟨hf, hd⟩ := profile_dominates a b c r hab hm0 hm12 h3 h2
  refine ⟨_, _, ht, hf, ?_⟩
  change c+r - (c+profileShift a b) ≤ _
  rw [add_sub_add_left_eq_sub]
  exact hd

/-- One rational curve works for the entire fibre and every slope λ ≥ 6.
Both pairs of orders are witnessed by actual local minimal equations. -/
theorem rational_fibre_extremal (z : ℚ) (hz : z ≠ 0) (hz' : z ≠ 1) :
    ∃ (E₀ : WeierstrassCurve ℚ) (_ : E₀.IsElliptic), E₀.j / 1728 = z ∧
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j / 1728 = z →
      ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p →
      ∃ d₀ f₀ d f, RealizedAt (rationalPlace hp) E₀ d₀ f₀ ∧
        RealizedAt (rationalPlace hp) E d f ∧ f₀ ≤ f ∧ d-d₀ ≤ 6*(f-f₀) := by
  let A := z.num
  let C : ℤ := z.den
  let B := A-C
  have hc : C ≠ 0 := Int.natCast_ne_zero.mpr z.den_ne_zero
  have hq : (A : ℚ) / C = z := by simpa only [A, C, Int.cast_natCast] using z.num_div_den
  have ha : A ≠ 0 := fun he => hz (by rw [← hq, he]; simp)
  have hb : B ≠ 0 := by
    intro he
    have he' : A = C := sub_eq_zero.mp he
    apply hz'
    rw [← hq, he', div_self (by exact_mod_cast hc : (C : ℚ) ≠ 0)]
  have hAB : IsCoprime A B := by
    have hAC : IsCoprime A C := z.isCoprime_num_den
    obtain ⟨x,y,hxy⟩ := hAC
    refine ⟨x+y,-y,?_⟩
    unfold B
    linear_combination hxy
  have h : A - B = C := sub_sub_cancel _ _
  obtain ⟨E₀,hE₀,hj₀,hall⟩ := simultaneous_minimal_lift ha hb hc hAB h
  refine ⟨E₀,hE₀,hj₀.trans hq,?_⟩
  intro E hE hj p hp h5
  obtain ⟨d,f,hd,hf,hle⟩ := rational_profile_dominates ha hb hc hAB h E
    (hj.trans hq.symm) hp h5
  exact ⟨_,_,d,f,hall p hp h5,hd,hf,hle⟩

end FormalDerivative.Szpiro
