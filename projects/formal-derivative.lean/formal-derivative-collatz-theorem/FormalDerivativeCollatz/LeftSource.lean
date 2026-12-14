import FormalDerivativeCollatz.RightGap

/-! Identify all positive left accumulation points of scaled preimages
by an exact orbit segment, with the original prescribed endpoint. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

def LeftReturns (x : ℝ) (y : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j ≥ J, ∃ n : ℕ,
    x-ε < (n:ℝ)/2^j ∧ (n:ℝ)/2^j < x ∧ shortcut^[j] n = y

def LeftSource (x : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ k r z : ℕ, z%3 ≠ 0 ∧ 3^(r+1)*(2^k*x) = z ∧ P (shortcut^[k] z)

private theorem integer_gap {x : ℝ} (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, |x-(m:ℝ)| < ε → x = m := by
  by_cases ht : ∃ z : ℕ, x = z
  · obtain ⟨z,rfl⟩ := ht
    refine ⟨1,one_pos,fun m hm => ?_⟩
    rw [abs_lt] at hm
    have hl : z < m+1 := by exact_mod_cast (show (z:ℝ) < m+1 by linarith)
    have hu : m < z+1 := by exact_mod_cast (show (m:ℝ) < z+1 by linarith)
    exact_mod_cast (show z = m by omega)
  push Not at ht
  obtain ⟨ε,hε,hgap⟩ := gap_from_naturals hx ht
  exact ⟨ε,hε,fun m h => (h.not_ge (hgap m)).elim⟩

private theorem left_last_block {x : ℝ} (hx : 0 < x) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ l : ℕ, ∀ k n : ℕ,
      x-δ < (n:ℝ)/2^(k+l) → (n:ℝ)/2^(k+l) < x →
      oddSteps (k+l) n ≤ r → r ≤ oddSteps k n →
      3^r*x = (shortcut^[k+l] n:ℝ) := by
  obtain ⟨ε,hε,hgap⟩ := integer_gap (by positivity : 0 < 3^r*x)
  let δ := ε/3^r
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 2)
  have hdl : 1/(2:ℝ)^l < δ := by
    rw [div_lt_iff₀ hd,mul_comm] at hl
    exact (div_lt_iff₀ (by positivity)).mpr hl
  refine ⟨δ,hd,l,fun k n hn hu hc h => ?_⟩
  rw [oddSteps_concat] at hc
  have he : oddSteps k n = r := by omega
  have hz : oddSteps l (shortcut^[k] n) = 0 := by omega
  have hp : shortcut^[k] n = 2^l * shortcut^[k+l] n := by
    rw [add_comm k,iterate_add_apply]
    exact zero_odd_steps hz
  have hlo := orbit_lower_real k n
  have hup := orbit_upper_real k n
  rw [he,hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hlo hup
  have ht : (n:ℝ)/2^k = 2^l*((n:ℝ)/2^(k+l)) := by rw [pow_add]; field_simp
  rw [ht,mul_left_comm] at hlo
  have hs : (shortcut^[k+l] n:ℝ) < 3^r*((n:ℝ)/2^(k+l)+1/2^l) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^l)
    rw [ht] at hup
    convert hup using 1
    field_simp
  have h₁ := le_of_mul_le_mul_left hlo (by positivity)
  have h₂ := mul_lt_mul_of_pos_left hn (by positivity : (0:ℝ) < 3^r)
  have h₃ := mul_lt_mul_of_pos_left (add_lt_add hu hdl) (by positivity : (0:ℝ) < 3^r)
  have heq : (3:ℝ)^r*δ = ε := by unfold δ; field_simp
  apply hgap
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,h₃,heq,hs]

private theorem sparse_left_source {x : ℝ} (hx : 0 < x) (P : ℕ → Prop) (r : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j ≥ J, ∃ n : ℕ,
      x-ε < (n:ℝ)/2^j ∧ (n:ℝ)/2^j < x ∧ P (shortcut^[j] n) ∧ oddSteps j n ≤ r) :
    LeftSource x P := by
  induction r generalizing x P with
  | zero =>
    obtain ⟨ε,he,hg⟩ := integer_gap hx
    obtain ⟨j,_,n,hn,hu,_,hc⟩ := h ε he 0
    have heq : (n:ℝ)/2^j = shortcut^[j] n := by
      rw [div_eq_iff (by positivity),mul_comm]
      exact_mod_cast zero_odd_steps (Nat.eq_zero_of_le_zero hc)
    rw [heq] at hn hu
    exact (hu.ne' (hg _ (by rw [abs_lt]; constructor <;> linarith))).elim
  | succ r ih =>
    obtain ⟨δ,hd,l,hl⟩ := left_last_block hx (r+1)
    by_contra hno
    have hs : LeftSource (2^l*x) (fun z => P (shortcut^[l] z)) := by
      apply ih (by positivity)
      intro ε hε J
      obtain ⟨j,hj,n,hn,hu,hp,hc⟩ := h (min δ (ε/2^l)) (lt_min hd (by positivity)) (J+l)
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l ≤ j by omega)
      rw [hk,add_comm l] at hn hu hp hc
      refine ⟨k,by omega,n,?_,?_,?_,?_⟩
      · have ht := (sub_le_sub_left (min_le_right δ (ε/2^l)) x).trans_lt hn
        have hh := mul_lt_mul_of_pos_left ht (by positivity : (0:ℝ) < 2^l)
        rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at hh
        convert hh using 1
        rw [pow_add]
        field_simp
      · convert mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ) < 2^l) using 1
        rw [pow_add]
        field_simp
      · rwa [add_comm k,iterate_add_apply] at hp
      · by_contra! hge
        have he := hl k n ((sub_le_sub_left (min_le_left _ _) _).trans_lt hn) hu hc hge
        have ho : 0 < oddSteps (k+l) n := by rw [oddSteps_concat]; omega
        exact hno ⟨0,r,_,shortcut_unit_of_odd_step ho,by simpa using he,hp⟩
    obtain ⟨k,t,z,hz,he,hp⟩ := hs
    exact hno ⟨l+k,t,z,hz,by rw [add_comm l,pow_add (2:ℝ),mul_assoc,he],
      by rw [iterate_add_apply]; exact hp⟩

theorem LeftReturns.source {x : ℝ} {y : ℕ} (h : LeftReturns x y) (hx : 0 < x) :
    LeftSource x (fun z => z = y) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((y:ℝ)/(x/2)) (by norm_num : (1:ℝ) < 3)
  rw [div_lt_iff₀ (by positivity)] at hr
  apply sparse_left_source hx _ r
  intro ε hε J
  obtain ⟨j,hj,n,hn,hu,he⟩ := h (min ε (x/2)) (lt_min hε (by positivity)) J
  refine ⟨j,hj,n,(sub_le_sub_left (min_le_left _ _) _).trans_lt hn,hu,he,?_⟩
  have hl : x/2 ≤ (n:ℝ)/2^j := by linarith [min_le_right ε (x/2)]
  by_contra! hc
  have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hc.le
  have hh := orbit_lower_real j n
  rw [he] at hh
  exact hr.not_ge ((mul_le_mul hs hl (by positivity) (by positivity)).trans hh)

end FormalDerivativeCollatz
