import FormalDerivativeSzpiro.MarkedPointRatio

/-! All alternatives have the same mixed Hasse reading. A dimension
gap forces one such reading to survive strictly after its target. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K I B A : Type*} [Fintype V] [Field K] [Fintype I] [Fintype B] [DecidableEq B]
variable {n d m L : ℕ}

theorem point_later_read (hm : 0 < m) (hL : 0 < L) (hD : d+m ≤ L*m)
    (hn : Fintype.card I * L ^ Fintype.card V < n * Fintype.card B)
    (z : Fin n → V → K) (u : Fin n → A → B → I → K) (a₀ : A)
    (P : Fin n → B → I → MvPolynomial V K)
    (hd : ∀ j c i, slotCap (fun _ => 1) d (P j c i))
    (ht : ∀ j c b, ∑ i, u j a₀ b i * eval (z j) (P j c i) = if c = b then 1 else 0)
    (hv : ∀ j t, j < t → ∀ c b a, (∑ i, C (u t a b i - u t a₀ b i) * P j c i) ∈
      (RingHom.ker (eval (z t))) ^ m) :
    ∃ j t, j < t ∧ ∃ c b, ∃ r : V →₀ ℕ, r.degree < m ∧ ∃ w : K, w ≠ 0 ∧
      ∀ a, (pointTranslate (z t) (∑ i, C (u t a b i) * P j c i)).coeff r = w := by
  by_contra h
  apply (point_dimension_gap V hm hL hD hn).not_ge
  refine point_packing_bound z (fun t => u t a₀) P hd ht ?_
  intro j t hjt c b
  rw [point_order_iff]
  intro r hr
  by_contra! hs
  refine h ⟨j,t,hjt,c,b,r,hs,_,mem_support_iff.mp hr,?_⟩
  intro a
  have hp := hv j t hjt c b a
  simp only [map_sub,sub_mul,sum_sub_distrib] at hp
  have he := notMem_support_iff.mp (fun hmem => hs.not_ge (point_ideal_order hp r hmem))
  rwa [map_sub,coeff_sub,sub_eq_zero] at he

end FormalDerivative.Szpiro.FieldProfile.Line
