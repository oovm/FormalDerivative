import FormalDerivativeSzpiro.MinimalOrders
import FormalDerivativeSzpiro.MordellReduction

/-!
# Simultaneous extremal orders in a fixed j-fibre

Write j/1728 = A/C, j/1728 - 1 = B/C, A − B = C.
Remove the cubes in A and squares in B. The same explicit short model
attains the extremal normalized orders at every tame prime. The results
here concern orders; they do not assume a bound on the global height.
-/

namespace FormalDerivative.Szpiro

/-- A = r s² x³, B = t y². This is the factor multiplying the whole
triple to recover the extremal representative, not a local choice. -/
def liftFactor {R : Type*} [CommRing R] (r s t : R) : R := r^8 * s^10 * t^9

def liftU {R : Type*} [CommRing R] (r s t x : R) : R := r^3 * s^4 * t^3 * x
def liftV {R : Type*} [CommRing R] (r s t y : R) : R := r^4 * s^5 * t^5 * y

theorem lift_mordell {R : Type*} [CommRing R] (r s t x y C : R)
    (h : r*s^2*x^3 - t*y^2 = C) :
    let U := liftU r s t x
    let V := liftV r s t y
    let M := liftFactor r s t
    U^3 = (r*s^2*x^3)*M ∧ V^2 = (t*y^2)*M ∧
      U^3 - V^2 = C*M ∧ (mordellModel U V).Δ = 12^3*(C*M) := by
  subst C
  simp only [mordellModel_discriminant, liftU, liftV, liftFactor]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A fixed normalized j-fibre has a preferred discriminant order and
a preferred bad-place charge. a,b,c are orders of a primitive triple. -/
def profileShift (a b : ℤ) : ℤ :=
  (if a % 3 = 1 then 8 else if a % 3 = 2 then 10 else 0) +
    (if b % 2 = 1 then 9 else 0)

def profileCharge (a b c : ℤ) : ℤ :=
  (if c = 0 then 0 else 1) + (if a % 3 = 0 then 0 else 2) +
    (if b % 2 = 0 then 0 else 2)

/-- Exactly the local patterns of a primitive nonzero additive triple. -/
def primitiveOrders (a b c : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (a = 0 ∨ b = 0) ∧
    (a = 0 ∨ c = 0) ∧ (b = 0 ∨ c = 0)

theorem profile_attained (a b c : ℤ) (hp : primitiveOrders a b c) :
    let h := profileShift a b
    0 ≤ h ∧ h < 12 ∧ (a+h) % 3 = 0 ∧ (b+h) % 2 = 0 ∧
      min (a+h) (b+h) = h ∧ orderCharge (c+h) h = profileCharge a b c := by
  unfold primitiveOrders at hp
  dsimp only [orderCharge, profileShift, profileCharge]
  split_ifs <;> omega

/-- Sharp for every slope 6+ε at once. The excess conductor is
nonnegative and costs at most six additional discriminant orders per unit. -/
theorem profile_dominates (a b c h : ℤ) (hp : primitiveOrders a b c)
    (h0 : 0 ≤ h) (hlt : h < 12) (h3 : (a+h) % 3 = 0) (h2 : (b+h) % 2 = 0) :
    profileCharge a b c ≤ orderCharge (c+h) h ∧
      h - profileShift a b ≤ 6 * (orderCharge (c+h) h - profileCharge a b c) := by
  unfold primitiveOrders at hp
  unfold orderCharge profileCharge profileShift
  split_ifs <;> omega

/-- The curve selected by the simultaneous lift has the same j-invariant:
the equality is cross-multiplied so it also holds over the integral base. -/
theorem lift_c4_ratio {R : Type*} [CommRing R] (r s t x y C : R)
    (h : r*s^2*x^3 - t*y^2 = C) :
    let E := mordellModel (liftU r s t x) (liftV r s t y)
    C * E.c₄^3 = 1728 * (r*s^2*x^3) * E.Δ := by
  dsimp only
  rw [mordellModel_c₄, (lift_mordell r s t x y C h).2.2.2]
  simp only [liftU, liftFactor]
  ring

end FormalDerivative.Szpiro
