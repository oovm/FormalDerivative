import FormalDerivativeCollatz.CoupledTargetSeparation

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

structure TargetSource (X R n : ℕ) : Prop where
  scale : 8 ≤ R
  size : 32^(512*R) ≤ n
  offset : 4*(R:ℝ)*log 2 ≤ log X - log n
  cuts : ∀ q h, ∃ u, PhaseCut n q (7*q+h) u

theorem target_offset {X R M n : ℕ} (hr : 8 ≤ R) (hn : 0 < n)
    (hu : n ≤ 3600000*M) (hx : 2^(7*R)*M ≤ X) :
    4*(R:ℝ)*log 2 ≤ log X - log n := by
  have h₁ : 3600000 ≤ (2:ℕ)^(3*R) :=
    (show 3600000 ≤ (2:ℕ)^24 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : 2^(4*R)*n ≤ X := by
    refine le_trans ?_ hx
    rw [show 7*R = 4*R+3*R by omega,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right _ h₁))
  have h₃ := log_le_log (by positivity : (0:ℝ) < 2^(4*R)*n)
    (by exact_mod_cast h₂ : (2:ℝ)^(4*R)*n ≤ X)
  rw [log_mul (by positivity) (by positivity),log_pow] at h₃
  push_cast at h₃
  linarith only [h₃]

theorem gridOrder_eventually (N : ℕ) : ∀ᶠ X : ℕ in atTop, N ≤ gridOrder X := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(N*5127))] with X hX
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_log_of_pow_le (by decide) hX)

theorem failure_target_source (hf : ¬IntegerCollatz) :
    ∀ᶠ X : ℕ in atTop, ∃ n, TargetSource X (gridOrder X) n := by
  rw [collatz_iff_octave] at hf
  push Not at hf
  obtain ⟨x,hx,ha,hb⟩ := hf
  filter_upwards [gridOrder_eventually (x+8),eventually_ge_atTop 1] with X hX hp
  let R := gridOrder X
  let M := X / 2^(7*R)
  have hr : x+8 ≤ R := hX
  have hm : 32^(1024*R) ≤ M := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; exact grid_scale rfl hp)
  have ht : 1024*R < 32^(1024*R) := Nat.lt_pow_self (by decide)
  obtain ⟨n,hl,hu,hc⟩ := octave_cut_all hx ⟨ha,hb⟩ (show x ≤ M by omega)
  have hn : 32^(512*R) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : 512*R ≤ 1024*R)).trans (by omega)
  refine ⟨n,⟨by omega,hn,target_offset (by omega) (by omega) hu (Nat.mul_div_le X _),?_⟩⟩
  intro q h
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := hc q h
  exact ⟨u,⟨h₁,h₂,h₃,h₄⟩⟩

theorem TargetSource.place {X R n k i : ℕ} {Y : ℝ} (hs : TargetSource X R n)
    (hp : 0 < X) (hk : RotationDenominator k) (hk' : 5 ≤ k) (hkd : k ≤ R.sqrt)
    (hi : i < R.sqrt/8) (hy : X ≤ Y) (hy' : Y ≤ 2*X) :
    ∃ u, TargetCut n R R.sqrt i u (log X-log n) ∧
      log Y < log u ∧ log (u+1:ℕ) < log Y + 6/k := by
  have h₁ := log_le_log (by positivity) hy
  have h₂ := log_le_log (lt_of_lt_of_le (by positivity) hy) hy'
  rw [log_mul (by positivity) (by positivity)] at h₂
  have ha := Nat.sqrt_le_self R
  have hb : 512*R < 32^(512*R) := Nat.lt_pow_self (by decide)
  obtain ⟨u,hu,hc,hd⟩ := place_target_cut (Nat.sqrt_le R) hi hk hk' hkd
    (by have := hs.size; omega) hs.offset (z := log Y-log n) (by linarith) (by linarith) hs.cuts
  exact ⟨u,hu,by linarith only [hc],by linarith only [hd]⟩

end FormalDerivativeCollatz.Coupling
