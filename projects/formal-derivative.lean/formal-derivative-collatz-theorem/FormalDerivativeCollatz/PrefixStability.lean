import FormalDerivativeCollatz.OddBoundary

/-! Dyadic prefixes read the same real number at all depths. Even prefixes
inherit their parent's color. Tripling a real coordinate introduces an
integer error of at most one relative to the odd Collatz branch. -/

namespace FormalDerivativeCollatz

open Filter
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def dyadicPrefix (x : ℝ) (j : ℕ) : ℕ := ⌊(2:ℝ)^j*x⌋₊

def PrefixStable (P : ℕ → Prop) (x : ℝ) : Prop :=
  ∀ᶠ j in atTop, P (dyadicPrefix x j)

def IsolatedOpposite (P : ℕ → Prop) (k : ℕ) : Prop :=
  P k ∧ ¬ P (2*k+1) ∧ P (k+1)

variable {P : ℕ → Prop} {x : ℝ}

theorem prefix_parent (x : ℝ) (j : ℕ) :
    dyadicPrefix x (j+1) / 2 = dyadicPrefix x j := by
  unfold dyadicPrefix
  rw [pow_succ',mul_assoc]
  simpa using Nat.cast_mul_floor_div_cancel (by decide : (2:ℕ) ≠ 0) ((2:ℝ)^j*x)

theorem prefix_triple (x : ℝ) (j : ℕ) :
    dyadicPrefix (3*x) j / 3 = dyadicPrefix x j := by
  unfold dyadicPrefix
  rw [mul_left_comm]
  simpa using Nat.cast_mul_floor_div_cancel (by decide : (3:ℕ) ≠ 0) ((2:ℝ)^j*x)

theorem prefix_stable_double (P : ℕ → Prop) (x : ℝ) :
    PrefixStable P (2*x) ↔ PrefixStable P x := by
  have hd (j : ℕ) : dyadicPrefix (2*x) j = dyadicPrefix x (j+1) := by
    rw [dyadicPrefix,dyadicPrefix,pow_succ,mul_assoc]
  simp only [PrefixStable,eventually_atTop,hd]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+1,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact hn k (by omega)
  · rintro ⟨n,hn⟩
    exact ⟨n,fun j hj => hn _ (by omega)⟩

theorem OrbitInvariant.even_iff (hP : OrbitInvariant P) (n : ℕ) :
    P (2*n) ↔ P n := orbitBit_eq_iff.mp (hP.double_bit n)

theorem OrbitInvariant.stable_of_odd_prefixes (hP : OrbitInvariant P)
    (ho : ∃ᶠ j in atTop, Odd (dyadicPrefix x j))
    (hs : ∀ᶠ j in atTop, Odd (dyadicPrefix x j) → P (dyadicPrefix x j)) :
    PrefixStable P x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  obtain ⟨n,hn,hn'⟩ := frequently_atTop.1 ho N
  apply eventually_atTop.2
  refine ⟨n,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact hN n hn hn'
  | succ j hj ih =>
    by_cases ht : Odd (dyadicPrefix x (j+1))
    · exact hN _ (by omega) ht
    rw [Nat.odd_iff] at ht
    have hp := prefix_parent x j
    rwa [show dyadicPrefix x (j+1) = 2*dyadicPrefix x j by omega,hP.even_iff]

theorem OrbitInvariant.stable_third (hP : OrbitInvariant P)
    (ho : ∃ᶠ j in atTop, Odd (dyadicPrefix x j))
    (hs : ∀ᶠ j in atTop, ∀ k, k ≤ dyadicPrefix (3*x) j + 1 →
      dyadicPrefix (3*x) j ≤ k+1 → P k) : PrefixStable P x := by
  apply hP.stable_of_odd_prefixes ho
  filter_upwards [hs] with j hj
  intro hodd
  have h := prefix_triple x j
  apply (hP _).mp
  rw [show ordinary (dyadicPrefix x j) = 3*dyadicPrefix x j+1 by
    simp [ordinary,Nat.odd_iff.mp hodd]]
  exact hj _ (by omega) (by omega)

theorem OrbitInvariant.odd_right_pair (hP : OrbitInvariant P) {n : ℕ} (ho : Odd n)
    (hn : P n) : P (4*n) ∧ P (4*n+1) := by
  have h4 (k : ℕ) : P (4*k) ↔ P k := by
    rw [show 4*k=2*(2*k) by omega,hP.even_iff,hP.even_iff]
  refine ⟨(h4 n).mpr hn,(hP _).mp ?_⟩
  rw [show ordinary (4*n+1) = 4*ordinary n by
    simp [ordinary,Nat.odd_iff.mp ho,show (4*n+1)%2 = 1 by omega]
    omega,h4,hP]
  exact hn

theorem OrbitInvariant.pair_persists (hP : OrbitInvariant P) {j : ℕ}
    (h₀ : P (dyadicPrefix x j)) (h₁ : P (dyadicPrefix x j+1))
    (hm : ∀ i ≥ j, ¬ IsolatedOpposite P (dyadicPrefix x i)) :
    ∀ i ≥ j, P (dyadicPrefix x i) ∧ P (dyadicPrefix x i+1) := by
  classical
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨h₀,h₁⟩
  | succ i hi ih =>
    have hb : P (2*dyadicPrefix x i+1) := by
      by_contra hn
      exact hm i hi ⟨ih.1,hn,ih.2⟩
    have he := prefix_parent x i
    rcases (show dyadicPrefix x (i+1) = 2*dyadicPrefix x i ∨
        dyadicPrefix x (i+1) = 2*dyadicPrefix x i+1 by omega) with h|h
    · rw [h,hP.even_iff]
      exact ⟨ih.1,hb⟩
    · rw [h,show 2*dyadicPrefix x i+1+1 = 2*(dyadicPrefix x i+1) by omega,hP.even_iff]
      exact ⟨hb,ih.2⟩

theorem OrbitInvariant.quarter_stable (hP : OrbitInvariant P) {n j : ℕ}
    (ho : Odd n) (hn : P n) (hx : dyadicPrefix x (j+2) = 4*n)
    (hm : ∀ i ≥ j+2, ¬ IsolatedOpposite P (dyadicPrefix x i)) :
    PrefixStable P x := by
  obtain ⟨ha,hb⟩ := hP.odd_right_pair ho hn
  rw [← hx] at ha hb
  exact eventually_atTop.2 ⟨j+2,fun i hi => (hP.pair_persists ha hb hm i hi).1⟩

end FormalDerivativeCollatz
