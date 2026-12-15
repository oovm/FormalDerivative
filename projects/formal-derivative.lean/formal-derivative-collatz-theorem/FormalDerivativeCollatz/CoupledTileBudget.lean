import FormalDerivativeCollatz.CoupledTileCollision

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A marker has no second occurrence within q steps of its center. Sliding
    a surrounding context by at most q then gives disjoint encodings. -/
theorem tile_context_count {I W : Type*} [Fintype I] [Fintype W] {q : ℕ}
    (code : I → Fin (q+1) → W)
    (hs : ∀ i j u v, code i u = code j v → u = v)
    (hc : ∀ i j u, code i u = code j u → i = j) :
    Fintype.card I * (q+1) ≤ Fintype.card W := by
  let f : I × Fin (q+1) → W := fun p => code p.1 p.2
  have hi : Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change code i u = code j v at he
    obtain rfl := hs i j u v he
    rw [hc i j u he]
  simpa using Fintype.card_le_of_injective f hi

/-- Transport across an entire periodic piece using just its two rational
    phases. The denominator and the signed phases are kept integral. -/
theorem tile_phase_transfer {x t l : ℕ} {d A B : ℤ}
    (he : (2:ℤ)^l * B = 3^oddSteps l (shortcut^[t] x) * A +
      d * (fineOffset l (shortcut^[t] x) : ℤ)) :
    d * cutValue x (t+l) - 2^(t+l) * B =
      3^oddSteps l (shortcut^[t] x) * (d * cutValue x t - 2^t * A) := by
  have hf := cutError_eq x t l
  unfold cutError at hf
  rw [pow_add]
  linear_combination d * hf - (2:ℤ)^t * he

/-- Summed height budget for a simultaneous exchange of independent rows.
    The removed rows are distinct and matched to their permissible times. -/
theorem tile_exchange_cost {r s : ℕ} (stamp cost : Fin r → ℕ)
    (shift : Fin s → ℕ) (pick : Fin s → Fin r) (hi : Injective pick) (b l e : ℕ)
    (ht : ∀ i, stamp (pick i) ≤ shift i + b)
    (hb : (∑ i, (shift i + b + l)) +
      (∑ j ∈ univ \ univ.image pick, stamp j) ≤
        (∑ j, (stamp j + cost j)) + e) :
    s * l ≤ (∑ j, cost j) + e := by
  classical
  have hsum : ∑ j ∈ univ.image pick, stamp j ≤ ∑ i, (shift i + b) := by
    rw [sum_image hi.injOn]
    exact sum_le_sum (fun i _ => ht i)
  have he := sum_sdiff (f := stamp) (show univ.image pick ⊆ (univ : Finset (Fin r)) from
    subset_univ _)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_add_distrib (s := (univ : Finset (Fin r)))] at hb
  omega

end FormalDerivativeCollatz.Coupling
