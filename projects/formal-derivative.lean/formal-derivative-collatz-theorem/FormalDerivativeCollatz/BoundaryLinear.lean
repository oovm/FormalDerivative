import FormalDerivativeCollatz.BoundaryLimit
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Integer dilations by two and three force a Lipschitz profile to be linear.
Work on the integers throughout, clearing denominators before comparison. -/

namespace FormalDerivativeCollatz

open Real
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem irrational_log_two_over_three : Irrational (log 2 / log 3) := by
  rintro ⟨q,hq⟩
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ := log_pos (by norm_num : (1:ℝ) < 3)
  have hqpos : (0:ℝ) < q := hq.symm ▸ div_pos h₂ h₃
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hqpos)
  have hd : 0 < q.den := q.pos
  rw [Rat.cast_def] at hq
  have he := (div_eq_div_iff (by positivity : (q.den:ℝ) ≠ 0) h₃.ne').mp hq
  have hpow : (2:ℝ)^q.den = 3^q.num.toNat := by
    apply Real.log_injOn_pos (pow_pos (by norm_num : (0:ℝ) < 2) q.den)
      (pow_pos (by norm_num : (0:ℝ) < 3) q.num.toNat)
    have hcast : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
    change log ((2:ℝ)^q.den) = log ((3:ℝ)^q.num.toNat)
    rw [Real.log_pow,Real.log_pow,hcast]
    linarith
  have heq : (2:ℕ)^q.den = 3^q.num.toNat := by exact_mod_cast hpow
  have hdiv : 2 ∣ (3:ℕ)^q.num.toNat := heq ▸ dvd_pow_self 2 hd.ne'
  exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow hdiv)

private def Dilation (H : ℕ → ℝ) (a : ℕ) : Prop :=
  ∀ n, H (a*n) = a*H n

private theorem dilation_mul {H : ℕ → ℝ} {a b : ℕ} (ha : Dilation H a)
    (hb : Dilation H b) : Dilation H (a*b) := by
  intro n
  rw [mul_assoc,ha,hb,Nat.cast_mul,mul_assoc]

private theorem dilation_ratio {H : ℕ → ℝ} (h₂ : Dilation H 2) (h₃ : Dilation H 3)
    (x : ℝ) (hx : x ∈ AddSubgroup.closure ({log 2, log 3} : Set ℝ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ exp x = a / (b:ℝ) ∧ Dilation H a ∧ Dilation H b := by
  have h₁ : Dilation H 1 := by intro n; simp
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨2,1,by decide,by decide,by simp [exp_log (by norm_num : (0:ℝ) < 2)],h₂,h₁⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨3,1,by decide,by decide,by simp [exp_log (by norm_num : (0:ℝ) < 3)],h₃,h₁⟩
  | zero => exact ⟨1,1,by decide,by decide,by simp,h₁,h₁⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,b,ha,hb,hx,ha',hb'⟩ := ix
    obtain ⟨c,d,hc,hd,hy,hc',hd'⟩ := iy
    exact ⟨a*c,b*d,by positivity,by positivity,by
      rw [exp_add,hx,hy,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul],
      dilation_mul ha' hc',dilation_mul hb' hd'⟩
  | neg x _ ix =>
    obtain ⟨a,b,ha,hb,hx,ha',hb'⟩ := ix
    exact ⟨b,a,hb,ha,by rw [exp_neg,hx,inv_div],hb',ha'⟩

theorem linear_of_two_three {H : ℕ → ℝ}
    (h₂ : ∀ n, H (2*n) = 2*H n) (h₃ : ∀ n, H (3*n) = 3*H n)
    (hl : ∀ m n, |H n - H m| ≤ |(n:ℝ) - m|) (n : ℕ) :
    H n = n*H 1 := by
  by_cases hn : n = 0
  · have h := h₂ 0
    simp only [mul_zero] at h
    simp only [hn,Nat.cast_zero,zero_mul]
    linarith
  have hd := dense_addSubgroupClosure_pair_iff.mpr irrational_log_two_over_three
  have h (x : ℝ) : |H n - exp x * H 1| ≤ |(n:ℝ) - exp x| := by
    refine hd.induction (P := fun t => |H n - exp t * H 1| ≤ |(n:ℝ) - exp t|) ?_ ?_ x
    · intro t ht
      obtain ⟨a,b,_,hb,he,ha',hb'⟩ := dilation_ratio (H := H)
        (by intro m; simpa using h₂ m) (by intro m; simpa using h₃ m) t ht
      have hw := hl (a*1) (b*n)
      rw [ha',hb',Nat.cast_mul,Nat.cast_mul,Nat.cast_one,mul_one] at hw
      rw [he,← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < b)]
      rw [← abs_of_pos (by positivity : (0:ℝ) < b),← abs_mul,← abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < b)]
      field_simp
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hw
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hw := h (log n)
  rw [exp_log (by positivity),sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hw
  exact hw

theorem OrbitInvariant.limit_linear {P : ℕ → Prop} (hP : OrbitInvariant P)
    (hj : ThinJumps P) (n : ℕ) : bitLimit P n = n * bitLimit P 1 :=
  linear_of_two_three (hP.limit_double hj) (hP.limit_triple hj) (hP.limit_lipschitz hj) n

end FormalDerivativeCollatz
