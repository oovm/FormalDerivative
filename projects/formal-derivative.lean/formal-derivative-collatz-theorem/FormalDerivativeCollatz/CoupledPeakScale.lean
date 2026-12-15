import FormalDerivativeCollatz.CoupledPeakPoint

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The common parameters are chosen before the word length. -/
structure WordScale (X A q : ℕ) : Prop where
  range : (gridOrder X).sqrt ≤ q ∧ q < 2*(gridOrder X).sqrt
  near : Nat.log 2 X < A+18*(gridOrder X).sqrt
  pos : 1 ≤ A
  size : 12 ≤ (gridOrder X).sqrt
  loc : ∀ u, BranchPoint A (4*(gridOrder X).sqrt) q u →
    X < u ∧ u+1 ≤ 2*X ∧ meshOrder X*(u+1) ≤ (meshOrder X+12)*X
  delay : ∀ u, BranchPoint A (4*(gridOrder X).sqrt) q u →
    ∀ l ≤ contactTime X, ∀ j, shortcut^[l] u ≠ shortcut^[j] (u+1)
  apart : ∀ u v, BranchPoint A (4*(gridOrder X).sqrt) q u →
    BranchPoint A (4*(gridOrder X).sqrt) q v → u ≠ v → ∀ L, ¬HighContact (gridOrder X) L u v

theorem word_scale {X : ℕ} (hx : 0 < X) (hk : 12 ≤ meshOrder X) :
    ∃ A q, WordScale X A q := by
  obtain ⟨hm,hkd⟩ := meshOrder_spec (by omega : 5 ≤ meshOrder X)
  let d := (gridOrder X).sqrt
  have hd : d ≤ gridOrder X := Nat.sqrt_le_self _
  have hr : gridOrder X*5127 ≤ Nat.log 2 X := Nat.div_mul_le_self _ _
  have ha : 12 ≤ d := hk.trans hkd
  have hb : d*d ≤ gridOrder X := Nat.sqrt_le _
  have hc : 12*d ≤ gridOrder X := (Nat.mul_le_mul_right d ha).trans hb
  obtain ⟨A,q,hq,hq',hA,hs⟩ := contact_mesh hx hm hk hkd (by omega)
  obtain ⟨h₁,h₂⟩ := contact_time_bound hA hq' (by omega)
  have hp : 1 ≤ A := by omega
  refine ⟨A,q,⟨hq,hq'⟩,hA,hp,ha,hs,fun u h => h.delay h₁ h₂,?_⟩
  have aux (u v : ℕ) (hu : BranchPoint A (4*d) q u) (hv : BranchPoint A (4*d) q v)
      (hlt : u < v) (L : ℕ) : ¬HighContact (gridOrder X) L u v :=
    hu.no_contact hv hp (by omega) (by omega) (hx.trans (hs u hu).1) hlt
  intro u v hu hv hn L
  rcases hn.lt_or_gt with h|h
  · exact aux u v hu hv h L
  · exact fun g => aux v u hv hu h L (highContact_symm g)

theorem WordScale.targets {X A q m : ℕ} (s : WordScale X A q) (hm : wordCost m ≤ q) :
    ∃ Y : Finset ℕ, Y.card = 2^(q-wordCost m) ∧
      ∀ y ∈ Y, ∀ f : Fin m → Fin 2, ∃ u : ℕ,
        WordPoint A (4*(gridOrder X).sqrt) q m f u ∧ ordinary^[A+8*wordCost m] (u+1) = y := by
  have hu : (2^(4*(gridOrder X).sqrt):ℕ)%3 ≠ 0 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨Y,hY,hy⟩ := binary_unit_relays hu (q-wordCost m)
  have := s.size
  exact ⟨Y,hY,fun y h f => word_point f (by omega) hm (hy y h)⟩

end FormalDerivativeCollatz.Coupling
