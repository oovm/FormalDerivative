import FormalDerivativeSzpiro.MarkedLine

/-! A maximizing logarithmic derivative incurs exactly the three-point
charge, including at ties. The selector is allowed to vary by place. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

theorem jac_sum {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (i : Fin 3) :
    jac t i + (jac t (i+1) + jac t (i+2)) = 0 := by
  have h : jac t 0 + (jac t 1 + jac t 2) = 0 := by
    change 1/(t+1) + (-(1/t) + 1/(t*(t+1))) = 0
    field_simp
    ring
  fin_cases i
  · exact h
  · change jac t 1 + (jac t 2 + jac t 0) = 0
    linear_combination h
  · change jac t 2 + (jac t 0 + jac t 1) = 0
    linear_combination h

variable [NumberField K]

theorem chart_ratio (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (i : Fin 3) :
    P.valuation K (chart t i) = 1 ↔
      P.valuation K (jac t (i+1)) = P.valuation K (jac t (i+2)) := by
  let V := P.valuation K
  have h : V (chart t i) * V (jac t (i+2)) = V (jac t (i+1)) := by
    rw [← map_mul]
    fin_cases i
    · change V ((t+1)*(1/(t*(t+1)))) = V (-(1/t))
      rw [Valuation.map_neg]
      congr 1
      field_simp
    · change V (t⁻¹*(1/(t+1))) = V (1/(t*(t+1)))
      congr 1
      field_simp
    · change V (t/(t+1)* -(1/t)) = V (1/(t+1))
      rw [mul_neg,Valuation.map_neg]
      congr 1
      field_simp
  have hn := V.ne_zero_iff.mpr (regular ht hs (i+2)).2
  change V (chart t i) = 1 ↔ V (jac t (i+1)) = V (jac t (i+2))
  rw [← h]
  exact ⟨fun e => by rw [e,one_mul],fun e => mul_right_cancel₀ hn (e.trans (one_mul _).symm)⟩

theorem maximal_unit (P : Place K) {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    {i : Fin 3} (hi : ∀ j, P.valuation K (jac t j) ≤ P.valuation K (jac t i)) :
    P.valuation K (chart t i) = 1 ↔
      ∀ j k, P.valuation K (jac t j) = P.valuation K (jac t k) := by
  rw [chart_ratio P ht hs]
  refine ⟨fun he => ?_,fun h => h _ _⟩
  let V := P.valuation K
  have hsum : jac t i = -(jac t (i+1) + jac t (i+2)) :=
    eq_neg_of_add_eq_zero_left (jac_sum ht hs i)
  have hl : V (jac t i) ≤ V (jac t (i+2)) := by
    rw [hsum,Valuation.map_neg]
    exact V.map_add_le he.le le_rfl
  have hmax := le_antisymm hl (hi (i+2))
  have hc : ∀ u v : Fin 3, v = u ∨ v = u+1 ∨ v = u+2 := by decide
  have hall (j : Fin 3) : V (jac t j) = V (jac t (i+2)) := by
    rcases hc i j with rfl|rfl|rfl
    · exact hmax
    · exact he
    · rfl
  exact fun j k => (hall j).trans (hall k).symm

noncomputable def penalty (t : K) (i : Fin 3) (P : Place K) : ℝ :=
  if P.valuation K (chart t i) = 1 then 0 else weight P

theorem select_finite {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    ∃ s : Place K → Fin 3,
      (∀ (P : Place K) j, P.valuation K (jac t j) ≤ P.valuation K (jac t (s P))) ∧
      (∑ᶠ P, penalty t (s P) P) = truncated (jac t) := by
  have h (P : Place K) : ∃ i, ∀ j, P.valuation K (jac t j) ≤ P.valuation K (jac t i) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => P.valuation K (jac t j)) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose s hs' using h
  refine ⟨s,hs',finsum_congr fun P => ?_⟩
  simp only [penalty,maximal_unit P ht hs (hs' P)]

end FormalDerivative.Szpiro.FieldProfile.Line
