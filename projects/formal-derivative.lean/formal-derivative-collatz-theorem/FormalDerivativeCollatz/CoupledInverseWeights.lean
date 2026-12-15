import FormalDerivativeCollatz.CoupledDescent
import FormalDerivativeCollatz.OddPreimages

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The residue weights vanish exactly on multiples of three. -/
def invWeight (y : ℕ) : ℕ :=
  ([0,480,763,0,331,385,0,191,525,0,611,691,0,497,303,0,242,1000,
    0,435,970,0,630,274,0,173,789] : List ℕ)[y % 27]?.getD 0

def invFactor (a : ℕ) : ℕ :=
  ([0,13103,8254,5200,3275,2063,1300,818,515,325,204,128,81,
    51,32,20,12,8,5] : List ℕ)[a]?.getD 0

def invChild (y a : ℕ) : ℕ := (2^a*y - 1)/3

def invAllowed (y a : ℕ) : Prop := 2^a*y%9 = 4 ∨ 2^a*y%9 = 7

instance (y a : ℕ) : Decidable (invAllowed y a) := by unfold invAllowed; infer_instance

def invRow (y : ℕ) : ℕ :=
  ∑ j ∈ range 18, if invAllowed y (j+1) then
    invFactor (j+1) * invWeight (invChild y (j+1)) else 0

theorem invWeight_bounds (y : ℕ) (hu : y % 3 ≠ 0) :
    0 < invWeight y ∧ invWeight y ≤ 1000 := by
  have tab : ∀ r : Fin 27, r.val % 3 ≠ 0 →
      0 < invWeight r.val ∧ invWeight r.val ≤ 1000 := by decide
  have h := tab ⟨y%27,by omega⟩ (by change y%27%3 ≠ 0; omega)
  simpa [invWeight] using h

theorem invFactor_cube (a : ℕ) (ha : a ≤ 18) :
    invFactor a ^ 3 * (2^a)^2 ≤ 10000^3 * 3^2 := by
  have tab : ∀ a : Fin 19, invFactor a.val ^ 3 * (2^a.val)^2 ≤ 10000^3 * 3^2 := by
    decide
  exact tab ⟨a,by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem invRow_table : ∀ r : Fin 81, 10100 * invWeight r.val ≤ invRow r.val := by
  decide +kernel

theorem invRow_lower (y : ℕ) : 10100 * invWeight y ≤ invRow y := by
  have hw : invWeight (y%81) = invWeight y := by
    unfold invWeight
    rw [show y%81%27 = y%27 by omega]
  have hr : invRow (y%81) = invRow y := by
    apply sum_congr rfl
    intro j _
    have hm : 2^(j+1)*(y%81)%81 = 2^(j+1)*y%81 := Nat.mul_mod_mod _ _ _
    have ha : invAllowed (y%81) (j+1) ↔ invAllowed y (j+1) := by
      unfold invAllowed
      omega
    simp only [ha]
    split
    · next h =>
        unfold invWeight invChild
        unfold invAllowed at h
        rw [show (2^(j+1)*(y%81)-1)/3%27 = (2^(j+1)*y-1)/3%27 by omega]
    · rfl
  have ht : 10100 * invWeight (y%81) ≤ invRow (y%81) := invRow_table ⟨y%81,by omega⟩
  rwa [hw,hr] at ht

end FormalDerivativeCollatz.Coupling
