import FormalDerivativeSzpiro.MarkedPointBasis
import FormalDerivativeSzpiro.MarkedSlotShift

/-! Keep the first coordinates as variables. Only the higher slots
require interpolation; an optional extra coordinate separates repeats. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {I J K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]

theorem point_slots {z : Fin n → J → K} (hz : Function.Injective z) (hn : n-1 ≤ p)
    (c : Fin n → I → WittVector p K) (ι : I → J)
    (h0 : ∀ t i, z t (ι i) = (c t i).coeff 0) :
    ∃ a : I → WittVector p (MvPolynomial J K),
      (∀ t i, WittVector.map (eval (z t)) (a i) = c t i) ∧
      (∀ i, (a i).coeff 0 = X (ι i)) ∧
      ∀ j : I × ℕ, slotCap (fun _ => 1) (p^j.2) ((a j.1).coeff j.2) := by
  choose P hP he using fun (i : I) (k : ℕ) =>
    point_interpolate hz (fun t => (c t i).coeff k)
  let a (i : I) := WittVector.mk p (fun k => if k = 0 then X (ι i) else P i k)
  refine ⟨a,?_,fun i => by simp [a],?_⟩
  · intro t i
    apply WittVector.ext
    intro k
    rw [WittVector.map_coeff]
    cases k with
    | zero => simpa only [a,WittVector.coeff_mk,ite_true,eval_X] using h0 t i
    | succ k => simpa only [a,WittVector.coeff_mk,Nat.succ_ne_zero,ite_false] using he i (k+1) t
  · rintro ⟨i,_|k⟩
    · simp only [a,WittVector.coeff_mk,ite_true,pow_zero]
      exact slotCap.var (w := fun _ => 1) _
    · simp only [a,WittVector.coeff_mk,Nat.succ_ne_zero,ite_false,pow_succ]
      exact fun b hb => (hP i (k+1) b hb).trans (hn.trans (le_mul_of_one_le_left
        (Nat.zero_le p) (Nat.succ_le_of_lt (pow_pos (Fact.out : Nat.Prime p).pos _))))

def taggedPoint (v : K) (z : I → K) : Option I → K
  | none => v
  | some i => z i

theorem tagged_slots {v : Fin n → K} (hv : Function.Injective v) (hn : n-1 ≤ p)
    (c : Fin n → I → WittVector p K) :
    ∃ a : I → WittVector p (MvPolynomial (Option I) K),
      (∀ t i, WittVector.map (eval (taggedPoint (v t) (fun r => (c t r).coeff 0))) (a i) = c t i) ∧
      (∀ i, (a i).coeff 0 = X (some i)) ∧
      ∀ j : I × ℕ, slotCap (fun _ => 1) (p^j.2) ((a j.1).coeff j.2) := by
  apply point_slots _ hn c some (fun _ _ => rfl)
  exact fun _ _ h => hv (congrFun h none)

end FormalDerivative.Szpiro.FieldProfile.Line
