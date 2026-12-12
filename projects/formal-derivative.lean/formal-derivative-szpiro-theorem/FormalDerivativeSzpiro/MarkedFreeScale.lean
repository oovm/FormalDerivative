import FormalDerivativeSzpiro.MarkedWittBatch

/-! No zero output is imposed away from the target. Scaling all Hasse
orders by a Frobenius power multiplies the exact minimum degree by it. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime] {A J : Type*} [CommRing A]

theorem expand_contact_difference {u v z : ZMod p} {P Q : (ZMod p)[X]} {m : ℕ}
    (h : (X - C z)^m ∣ C u * P - C v * Q) (s : ℕ) :
    (X - C z)^(m*p^s) ∣ C u * expand (ZMod p) (p^s) P - C v * expand (ZMod p) (p^s) Q := by
  have hd := map_dvd (expand (ZMod p) (p^s)) h
  have he : expand (ZMod p) (p^s) (X - C z) = (X - C z)^(p^s) := by
    rw [map_sub, expand_X, expand_C, sub_pow_expChar_pow, ← map_pow, ZMod.pow_card_pow]
  rw [map_pow, he, ← pow_mul, Nat.mul_comm (p^s), map_sub, map_mul, map_mul,
    expand_C, expand_C] at hd
  exact hd

theorem pair_jet_expand {d D : ℕ} {z x y : J → A} {m : J → ℕ} {t : J}
    {red : A →+* ZMod p} (s : ℕ) (hd : d*p^s ≤ D)
    (h : pairJets red d z x y m t) :
    pairJets red D z x y (fun j => m j * p^s) t := by
  obtain ⟨P,Q,hP,hQ,he,ht⟩ := h
  refine ⟨expand _ (p^s) P, expand _ (p^s) Q, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_expand]
    exact (Nat.mul_le_mul_right _ hP).trans hd
  · rw [natDegree_expand]
    exact (Nat.mul_le_mul_right _ hQ).trans hd
  · intro j
    exact (jet_difference_iff _ _ _ _ _ _).mp
      (expand_contact_difference ((jet_difference_iff _ _ _ _ _ _).mpr (he j)) s)
  · have hr (k : ℕ) : eval (red (z t)) (hasseDeriv k (1 : (ZMod p)[X])) =
        if k = 0 then 1 else 0 := by rw [← taylor_coeff, taylor_one, coeff_C]
    have h1 := expand_contact_difference ((jet_difference_iff (red (z t)) (red (y t)) 1
      Q 1 (m t)).mpr fun k hk => by rw [one_mul,hr]; exact ht k hk) s
    rw [map_one (expand (ZMod p) (p^s))] at h1
    intro k hk
    simpa only [one_mul,hr] using (jet_difference_iff _ _ _ _ _ _).mp h1 k hk

theorem pair_jet_scale_iff (red : A →+* ZMod p) (s D : ℕ)
    (z x y : J → A) (m : J → ℕ) (t : J) :
    pairJets red D z x y (fun j => m j * p^s) t ↔
      pairJets red (D / p^s) z x y m t := by
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  exact ⟨pair_jet_contract ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)),
    pair_jet_expand s (Nat.div_mul_le_self _ _)⟩

end FormalDerivative.Szpiro.FieldProfile.Line
