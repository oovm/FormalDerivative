import FormalDerivativeSzpiro.MarkedSlotCarry

/-! One nonzero translated coefficient must receive a contribution
from a single source monomial, chosen before any of the weight tests. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {I : Type*} {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ}

theorem slot_shift_monomial (hd : ∀ i j, i ≤ j → d i * p^(j-i) ≤ d j)
    (c : I → WittVector p (ZMod p)) (a : I × ℕ →₀ ℕ) (r : ZMod p) :
    slotCap (fun i : I × ℕ => d i.2) (slotCost (fun i => d i.2) a)
      (slotShift c (monomial a r)) := by
  let w : I × ℕ → ℕ := fun i => d i.2
  have h (s : Finset (I × ℕ)) :
      slotCap w (∑ i ∈ s, w i * a i) (∏ i ∈ s, slotShift c (X i) ^ a i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty,← map_one (C : ZMod p →+* MvPolynomial (I × ℕ) (ZMod p))]
      exact slotCap.const _
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi]
      exact ((slot_shift_variable hd c i).pow (a i)).mul ih
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  simp_rw [map_pow]
  have hC : slotCap w 0 (slotShift c (C r)) := by
    rw [slotShift,eval₂Hom_C]
    exact slotCap.const _
  have hprod := hC.mul (h a.support)
  rw [zero_add] at hprod
  exact hprod

theorem slot_shift_source {c : I → WittVector p (ZMod p)} {F : MvPolynomial (I × ℕ) (ZMod p)}
    {b : I × ℕ →₀ ℕ} (hb : b ∈ (slotShift c F).support) :
    ∃ a ∈ F.support, b ∈ (slotShift c (monomial a (F.coeff a))).support ∧
      ∀ d : ℕ → ℕ, (∀ i j, i ≤ j → d i * p^(j-i) ≤ d j) →
        slotCost (fun i => d i.2) b ≤ slotCost (fun i => d i.2) a := by
  have h : ∃ a ∈ F.support, b ∈ (slotShift c (monomial a (F.coeff a))).support := by
    by_contra! hn
    apply mem_support_iff.mp hb
    have hall : (∑ a ∈ F.support, slotShift c (monomial a (F.coeff a))).coeff b = 0 := by
      simp
      exact sum_eq_zero fun a ha => notMem_support_iff.mp (hn a ha)
    rw [← map_sum,← F.as_sum] at hall
    exact hall
  obtain ⟨a,ha,hb'⟩ := h
  exact ⟨a,ha,hb',fun _ hd => slot_shift_monomial hd c a _ b hb'⟩

end FormalDerivative.Szpiro.FieldProfile.Line
