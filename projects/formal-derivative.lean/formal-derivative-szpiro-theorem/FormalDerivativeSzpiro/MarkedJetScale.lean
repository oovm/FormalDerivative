import FormalDerivativeSzpiro.MarkedJetContract

/-! The same projection is used on both columns, at every point and
on the target equation. The Frobenius exponent may depend on the prime. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

theorem jet_difference_iff {R : Type*} [CommRing R] (z u v : R) (P Q : R[X]) (m : ℕ) :
    (X - C z)^m ∣ C u * P - C v * Q ↔
      ∀ k < m, u * eval z (hasseDeriv k P) = v * eval z (hasseDeriv k Q) := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  simp only [taylor_coeff]
  simp only [map_sub, ← smul_eq_C_mul, map_smul, eval_sub, eval_smul,
    smul_eq_mul, sub_eq_zero]

private theorem unit_read {R : Type*} [CommRing R] (z : R) (k : ℕ) :
    eval z (hasseDeriv k (1 : R[X])) = if k = 0 then 1 else 0 := by
  rw [← taylor_coeff, taylor_one, coeff_C]

variable {J : Type*}

theorem pair_jet_contract {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    {s D d : ℕ} {z x y : J → A} {m : J → ℕ} {t : J} {red : A →+* ZMod p}
    (hD : D < (d+1)*p^s)
    (h : pairJets red D z x y (fun j => m j * p^s) t) :
    pairJets red d z x y m t := by
  obtain ⟨P,Q,hP,hQ,he,hn⟩ := h
  have hq : p^s ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  refine ⟨contract (p^s) P,contract (p^s) Q,contract_degree_cap hq (hP.trans_lt hD),
    contract_degree_cap hq (hQ.trans_lt hD),?_,?_⟩
  · intro j
    have hj := contract_contact (s := s) (m := m j)
      ((jet_difference_iff (red (z j)) (red (x j)) (red (y j)) P Q _).mpr (he j))
    rw [contract_difference hq] at hj
    exact (jet_difference_iff _ _ _ _ _ _).mp hj
  · have ht := contract_contact (s := s) (m := m t)
      ((jet_difference_iff (red (z t)) (red (y t)) 1 Q 1 (m t * p^s)).mpr
        (fun k hk => by rw [one_mul, unit_read]; exact hn k hk))
    have h1 : contract (p^s) (1 : (ZMod p)[X]) = 1 := by
      simpa only [map_one] using (contract_C (p := p^s) (1 : ZMod p))
    rw [contract_difference hq, h1] at ht
    intro k hk
    simpa only [one_mul, unit_read] using (jet_difference_iff _ _ _ _ _ _).mp ht k hk

theorem scaled_jet_budget {K : Type*} [Field K] [NumberField K] [Fintype J]
    {d : ℕ} {z x y : J → 𝓞 K} {m : J → ℕ} {t : J}
    (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : Function.Injective (fun j => (y j : K) / (x j : K))) (ht : 0 < m t)
    (h : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p) (s D : ℕ),
      n < p ∧ D < (d+1)*p^s ∧ pairJets red D z x y (fun j => m j * p^s) t) :
    (∑ j, (m j - 1)) < 2*d ∨ (∑ j, if j = t then 0 else m j) ≤ d := by
  refine jet_matching_budget hz hx hr ht ?_
  intro n
  obtain ⟨p,hp,red,s,D,hn,hD,hs⟩ := h n
  exact ⟨p,hp,red,hn,pair_jet_contract hD hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
