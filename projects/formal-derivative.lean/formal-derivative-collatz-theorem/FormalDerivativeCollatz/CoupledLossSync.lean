import FormalDerivativeCollatz.CoupledLossClose

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j u v H : ℕ}

theorem loss_angle_order {m n : ℕ} {k : ℤ} (hm : m ≤ n+2*H)
    (hc : |((m:ℝ)-n)*binaryAngle-k| < 1 / ((3:ℝ)^(2*H)+1)) : m ≤ n := by
  by_contra! hh
  have ha := prefix_integer_gap (show 0 < m-n by omega) k
  rw [Nat.cast_sub hh.le,abs_sub_comm] at ha
  have hb : (3:ℝ)^(m-n) ≤ 3^(2*H) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact hc.not_ge ((one_div_le_one_div_of_le (by positivity) (add_le_add hb le_rfl)).trans ha)

/-- A short rectangle away from low inputs supports a single signed
    lag and a single integral cut, even when the two time ranges overlap. -/
theorem loss_cut_sync (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hH : 0 < H)
    (hi : i ≤ u+H) (hu : u ≤ i+H) (hj : j ≤ v+H) (hv : v ≤ j+H)
    (bi : 2^(13*H) ≤ x i) (bu : 2^(13*H) ≤ x u)
    (bj : 2^(13*H) ≤ x j) (bv : 2^(13*H) ≤ x v)
    (hl : dyadLoss (x i) (x j) = 1) (hl' : dyadLoss (x u) (x v) = 1) :
    i+v = u+j ∧ lagTail x u - lagTail x v < lagTail x (i+1) - lagTail x (j+1) := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  obtain ⟨k,hk,hk'⟩ := loss_cut h hp hl
  obtain ⟨l,hl,hl'⟩ := loss_cut h hp hl'
  have ha := loss_cut_close h ho hH hu hj bu bj hk' hl
  have hb := loss_cut_close h ho hH hi hv bi bv hl' hk
  have h₁ : i+v ≤ u+j := by
    apply loss_angle_order (H := H) (k := k-l) (by omega)
    rw [abs_lt]
    push_cast
    constructor <;> linarith only [ha,hb]
  have h₂ : u+j ≤ i+v := by
    apply loss_angle_order (H := H) (k := l-k) (by omega)
    rw [abs_lt]
    push_cast
    constructor <;> linarith only [ha,hb]
  have he := h₁.antisymm h₂
  have ht : (i:ℝ)+v = u+j := by exact_mod_cast he
  have hd : ((i:ℝ)-j)*binaryAngle = ((u:ℝ)-v)*binaryAngle := by
    rw [show (i:ℝ)-j = u-v by linarith only [ht]]
  have hw : 1 / ((3:ℝ)^(2*H)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (0:ℝ) ≤ 3^(2*H) by positivity]
  have hk₁ : k < l+1 := by
    exact_mod_cast (show (k:ℝ) < l+1 by linarith only [hb,hw,hd])
  have hk₂ : l < k+1 := by
    exact_mod_cast (show (l:ℝ) < k+1 by linarith only [ha,hw,hd])
  have he' : l = k := by omega
  subst l
  exact ⟨he,by linarith only [hk',hl,hd]⟩

end FormalDerivativeCollatz.Coupling
