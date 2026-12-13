import FormalDerivativeSzpiro.MarkedTraceTower

/-! A deep contact with minus one transports to a contact with plus one. At every later level the order of the plus factor is exactly the order of two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_deep_square (P : Place K) {x : K}
    (h : P.valuation K (x+1) < P.valuation K 2) :
    P.valuation K (x^2-1) < P.valuation K 2 := by
  let v := P.valuation K
  have h2 : v 2 ≤ 1 := by
    rw [show (2:K) = 1+1 by norm_num]
    exact v.map_add_le (map_one _).le (map_one _).le
  have hm : v (x-1) ≤ 1 := by
    rw [show x-1 = (x+1) + -(2:K) by ring]
    exact v.map_add_le (h.le.trans h2) (by rwa [Valuation.map_neg])
  rw [show x^2-1 = (x+1)*(x-1) by ring,map_mul]
  exact (mul_le_of_le_one_right zero_le hm).trans_lt h

theorem trace_deep_propagate (P : Place K) {x : K}
    (h : P.valuation K (x-1) < P.valuation K 2) :
    P.valuation K (x+1) = P.valuation K 2 ∧
      P.valuation K (x^2-1) < P.valuation K 2 := by
  let v := P.valuation K
  have h2 : v 2 ≤ 1 := by
    rw [show (2:K) = 1+1 by norm_num]
    exact v.map_add_le (map_one _).le (map_one _).le
  have he : v (x+1) = v 2 := by
    rw [show x+1 = (x-1)+2 by ring]
    exact v.map_add_eq_of_lt_right h
  refine ⟨he,?_⟩
  rw [show x^2-1 = (x-1)*(x+1) by ring,map_mul]
  exact (mul_le_of_le_one_right zero_le (he.le.trans h2)).trans_lt h

theorem trace_orbit_exact (P : Place K) (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    {i j : ℕ} (hij : i < j) (hi : P.valuation K (u i + 1) < P.valuation K 2) :
    P.valuation K (u j + 1) = P.valuation K 2 := by
  have ht : P.valuation K (u j - 1) < P.valuation K 2 := by
    induction j,hij using Nat.le_induction with
    | base => rw [hu]; exact trace_deep_square P hi
    | succ j _ ih => rw [hu]; exact (trace_deep_propagate P ih).2
  exact (trace_deep_propagate P ht).1

theorem trace_orbit_order (P : Place K) (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    {i j : ℕ} (hij : i < j) (hi : u i + 1 ≠ 0) (hj : u j + 1 ≠ 0)
    (h : ord P 2 < ord P (u i + 1)) : ord P (u j + 1) = ord P 2 := by
  have h2 : (2:K) ≠ 0 := by norm_num
  have hv : P.valuation K (u i + 1) < P.valuation K 2 := by
    rw [ord_spec P hi,ord_spec P h2,WithZero.exp_lt_exp]
    omega
  have he := trace_orbit_exact P u hu hij hv
  rw [ord_spec P hj,ord_spec P h2,WithZero.exp_inj] at he
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
