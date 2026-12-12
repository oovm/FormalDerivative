import FormalDerivativeSzpiro.MarkedFreeBound

/-! The same target can be normalized at exact degree T times the
common jet length. The non-target values need not vanish. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {A J : Type*} [CommRing A] [Fintype J] {p : ℕ} [Fact p.Prime]
variable {f : A →+* ZMod p} {z x y : J → A} {t : J} {T : ℕ} {b : ZMod p}

theorem free_jet_exact (hb : b ≠ 0) (hz : Function.Injective (fun j => f (z j)))
    (hx : ∀ j, f (x j) ≠ 0) (ht : f (y t) * f (z t)^T ≠ 0)
    (hr : ∀ j, f (x j) * (b - f (z j))^T = f (y j) * f (z j)^T)
    (hn : 2*T ≤ Fintype.card J) (s D : ℕ) :
    pairJets f D z x y (fun _ => p^s) t ↔ T*p^s ≤ D := by
  have h := pair_jet_scale_iff f s D z x y (fun _ => 1) t
  simp only [one_mul] at h
  rw [h, free_pair_exact hb hz hx ht hr hn, Nat.le_div_iff_mul_le (pow_pos
    (Fact.out : Nat.Prime p).pos s)]

theorem free_power_exact {u : A} (hb : f u ≠ 0) (hz : Function.Injective (fun j => f (z j)))
    (hx : ∀ j, f (x j) ≠ 0) (hy : f (y t) ≠ 0) (ht : f (z t) ≠ 0)
    (hr : ∀ j, x j * (u - z j) = y j * z j)
    (hn : 2*T ≤ Fintype.card J) (s D : ℕ) :
    pairJets f D z (fun j => x j ^ T) (fun j => y j ^ T) (fun _ => p^s) t ↔ T*p^s ≤ D := by
  refine free_jet_exact hb hz (fun j => ?_) ?_ (fun j => ?_) hn s D
  · rw [map_pow]
    exact pow_ne_zero _ (hx j)
  · rw [map_pow]
    exact mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ ht)
  · simp only [map_pow, ← mul_pow, ← map_sub, ← map_mul, hr j]

end FormalDerivative.Szpiro.FieldProfile.Line
