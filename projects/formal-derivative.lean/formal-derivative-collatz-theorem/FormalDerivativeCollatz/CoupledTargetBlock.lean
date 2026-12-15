import FormalDerivativeCollatz.CoupledTargetMesh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The origin w stays fixed when the desired position in a doubling interval changes. -/
def TargetCut (n R d i u : ℕ) (w : ℝ) : Prop :=
  ∃ q a : ℕ, 4*d*i ≤ q ∧ q < 4*d*i+d ∧ 2*q ≤ R ∧
    w ≤ a*log 2-q*log 3 ∧ a*log 2-q*log 3 ≤ w+2*log 2 ∧ PhaseCut n q a u

theorem target_block_size {R d i k q : ℕ} (hd : d*d ≤ R) (hi : i < d/8)
    (hk : k ≤ d) (hq : q < 4*d*i+k) : 2*q ≤ R := by
  have h := Nat.mul_le_mul_left d (show 8*i+2 ≤ d by omega)
  linarith only [h,hd,hk,hq]

theorem target_label_bounds {R q a k : ℕ} {w z : ℝ} (hk : 5 ≤ k)
    (hq : 2*q ≤ R) (hw : 4*(R:ℝ)*log 2 ≤ w) (hz : w ≤ z) (hz' : z ≤ w+log 2)
    (hl : 0 < a*log 2-q*log 3-z) (hu : a*log 2-q*log 3-z < 5*log 2/k) :
    7*q ≤ a ∧ w ≤ a*log 2-q*log 3 ∧ a*log 2-q*log 3 ≤ w+2*log 2 := by
  have h₂ : (0:ℝ) < log 2 := log_pos (by norm_num)
  have h₃ : (0:ℝ) < log 3 := log_pos (by norm_num)
  have ha : (7:ℝ)*q ≤ 4*R := by exact_mod_cast (show 7*q ≤ 4*R by omega)
  have hb : (7:ℝ)*q ≤ a := by
    apply le_of_mul_le_mul_right _ h₂
    linarith only [mul_le_mul_of_nonneg_right ha h₂.le,hw,hz,hl,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) q) h₃.le]
  exact ⟨by exact_mod_cast hb,by linarith only [hz,hl],
    by linarith only [hu,hz',(target_mesh_width hk).1]⟩

theorem target_cut_position {n q a u k : ℕ} {z : ℝ}
    (hk : 5 ≤ k) (hn : 2*k ≤ n) (hc : PhaseCut n q a u)
    (hl : 0 < a*log 2-q*log 3-z) (hu : a*log 2-q*log 3-z < 5*log 2/k) :
    log n+z < log u ∧ log (u+1:ℕ) < log n+z+6/k := by
  have hp : 0 < n := by omega
  have hx := (hc.tag hp (Or.inl rfl)).1
  have hm := log_lt_log (by positivity : (0:ℝ) < 2^a*n)
    (by exact_mod_cast hc.lower : (2:ℝ)^a*n < 3^q*u)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hm
  have ht := (abs_le.mp (hc.tag hp (Or.inr rfl)).2).2
  unfold labelError at ht
  have hb : 2/(n:ℝ) ≤ 1/k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hn
  refine ⟨by linarith only [hl,hm],?_⟩
  rw [show (6:ℝ)/k = 5/k + 1/k by ring]
  linarith only [ht,hb,hu,(target_mesh_width hk).2]

theorem place_target_cut {R d k i n : ℕ} {w z : ℝ}
    (hd : d*d ≤ R) (hi : i < d/8) (hk : RotationDenominator k) (hk' : 5 ≤ k)
    (hkd : k ≤ d) (hn : 2*k ≤ n) (hw : 4*(R:ℝ)*log 2 ≤ w)
    (hz : w ≤ z) (hz' : z ≤ w+log 2)
    (hc : ∀ q h, ∃ u, PhaseCut n q (7*q+h) u) :
    ∃ u, TargetCut n R d i u w ∧ log n+z < log u ∧ log (u+1:ℕ) < log n+z+6/k := by
  have h₂ : (0:ℝ) < log 2 := log_pos (by norm_num)
  obtain ⟨q,a,ha,hb,hl,hu⟩ := target_mesh hk (4*d*i) (le_trans (by positivity) (hw.trans hz))
  have hq := target_block_size hd hi hkd hb
  obtain ⟨hqa,h₁,h₂'⟩ := target_label_bounds hk' hq hw hz hz' hl hu
  obtain ⟨u,hu'⟩ := hc q (a-7*q)
  rw [Nat.add_sub_of_le hqa] at hu'
  exact ⟨u,⟨q,a,ha,by omega,hq,h₁,h₂',hu'⟩,target_cut_position hk' hn hu' hl hu⟩

end FormalDerivativeCollatz.Coupling
