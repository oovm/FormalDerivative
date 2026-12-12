import FormalDerivativeSzpiro.ClassSupport
import FormalDerivativeSzpiro.Elliptic

/-! The local optimum for an arbitrary non-special j, without a chosen
numerator and denominator or any principal ideal assumption. -/
namespace FormalDerivative.Szpiro
open WeierstrassCurve IsDedekindDomain NumberField
open scoped Classical WithZero

def bestShift (m : ℤ) : ℤ := if m % 6 = 0 then 0 else m % 6 + 6

theorem bestShift_dominates (n m r : ℤ) (hn : 0 ≤ n) (hr : 0 ≤ r) (hlt : r < 12)
    (he : r % 6 = m % 6) :
    let s := bestShift m
    orderCharge (n+s) s ≤ orderCharge (n+r) r ∧
      r-s ≤ 6*(orderCharge (n+r) r - orderCharge (n+s) s) := by
  dsimp only [bestShift, orderCharge]
  split_ifs <;> omega

theorem bestShift_flip (m : ℤ) :
    (m + 6*(if m % 12 = bestShift m then 0 else 1)) % 12 = bestShift m := by
  unfold bestShift
  split_ifs <;> omega

namespace FieldProfile
variable {K : Type*} [Field K] [NumberField K]

noncomputable def ord (P : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (P.valuation K x)

noncomputable def pole (P : HeightOneSpectrum (𝓞 K)) (z : K) : ℤ :=
  max 0 (-ord P z)

noncomputable def common (P : HeightOneSpectrum (𝓞 K)) (u v : K) : ℤ :=
  min (3 * ord P u) (2 * ord P v)

noncomputable def base (z : K) : K := z / (z-1)

noncomputable def raw (P : HeightOneSpectrum (𝓞 K)) (z : K) : ℤ :=
  common P (base z) (base z)

theorem ord_spec (P : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    P.valuation K x = WithZero.exp (-ord P x) := by
  rw [ord, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]

theorem ord_mul (P : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord P (x*y) = ord P x + ord P y := by
  have he := (ord_spec P (mul_ne_zero hx hy)).symm
  rw [map_mul, ord_spec P hx, ord_spec P hy, ← WithZero.exp_add, WithZero.exp_inj] at he
  omega

theorem ord_pow (P : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (k : ℕ) :
    ord P (x^k) = k * ord P x := by
  have he := (ord_spec P (pow_ne_zero k hx)).symm
  rw [map_pow, ord_spec P hx, ← WithZero.exp_nsmul, WithZero.exp_inj,
    nsmul_eq_mul, mul_neg, neg_inj] at he
  exact he

theorem short_orders_at (P : HeightOneSpectrum (𝓞 K)) (h12 : P.valuation K 12 = 1)
    {u v z : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : u^3-v^2 ≠ 0)
    (hz : u^3 / (u^3-v^2) = z) :
    let r := common P u v % 12
    RealizedAt P (mordellModel u v) (pole P z+r) (orderCharge (pole P z+r) r) := by
  have hm := minimal_at_place_of_unit P h12 hu hv hw rfl
  have hn := normalized_j_pole (P.valuation K) (ord_spec P hu) (ord_spec P hv) (ord_spec P hw)
  rw [hz] at hn
  have he : pole P z = ord P (u^3-v^2) - common P u v := by
    simpa only [pole, ord, neg_neg, common] using hn
  dsimp only
  rw [he, Int.emod_def, show ord P (u^3-v^2) - common P u v +
    (common P u v - 12 * (common P u v / 12)) =
    ord P (u^3-v^2) - 12 * (common P u v / 12) by ring]
  exact hm

theorem possible_shift (P : HeightOneSpectrum (𝓞 K)) (h12 : P.valuation K 12 = 1)
    {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j / 1728 = z) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 12 ∧ r % 6 = raw P z % 6 ∧
      RealizedAt P E (pole P z+r) (orderCharge (pole P z+r) r) := by
  obtain ⟨C,u,v,he⟩ := short_equation E (by norm_num)
  have hn := (C • E).isUnit_Δ.ne_zero
  rw [he, mordellModel_discriminant] at hn
  have hw := right_ne_zero_of_mul hn
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hq : u^3/(u^3-v^2) = z := by
    rw [← hj, ← ht, j_eq, he, mordellModel_discriminant, mordellModel_c₄]
    field_simp
    ring
  have hu : u ≠ 0 := by
    intro h
    exact hz (by rw [← hq,h]; simp)
  have hv : v ≠ 0 := by
    intro h
    exact hz' (by rw [← hq,h]; simp [hu])
  have hbase : base z ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  have heq : u^3 = base z * v^2 := by
    have hh := (div_eq_iff hw).mp hq
    rw [base, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hz')]
    linear_combination -hh
  have hor := congrArg (ord P) heq
  rw [ord_mul P hbase (pow_ne_zero 2 hv), ord_pow P hu, ord_pow P hv] at hor
  norm_num only [Nat.cast_ofNat] at hor
  refine ⟨common P u v % 12, by omega, by omega, ?_, ?_⟩
  · unfold raw common
    omega
  · rw [← realize_change E C, he]
    exact short_orders_at P h12 hu hv hw hq

end FieldProfile
end FormalDerivative.Szpiro
