import FormalDerivativeSzpiro.MarkedFreeHeight

/-! A separated block of 2d+2 values kills the entire homogeneous
interpolation kernel at degree d, including pairs with a common factor. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Height NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem gap_drop {x y X Y E L : ℝ} (hL : 0 ≤ L) (he : 0 ≤ E)
    (hx : 0 ≤ x) (h₁ : X ≤ 3*x) (h₂ : y ≤ 4*Y)
    (h : L * 32 * (x + E) < y) : L * (X + E) < Y := by
  have hm := mul_le_mul_of_nonneg_left (show 4 * (X + E) ≤ 32 * (x + E) by linarith) hL
  linarith

theorem free_gap_vanish {n d : ℕ} {z r : Fin n → K} {P Q : K[X]} {E : ℝ}
    (hn : 2*d+2 ≤ n) (hz : Function.Injective z)
    (he : totalWeight K * Real.log 2 ≤ E) (hc : ∀ i, logHeight₁ (z i) ≤ E)
    (hg : ∀ i j, i < j → 32^(d+1) * (logHeight₁ (r i) + E) < logHeight₁ (r j))
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hm : ∀ i, P.eval (z i) = r i * Q.eval (z i)) : P = 0 ∧ Q = 0 := by
  induction d generalizing n P Q with
  | zero =>
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : r i ≠ r j := by
      have h := hg i j (by simp [i,j])
      norm_num at h
      intro h'
      rw [← h'] at h
      linarith only [h,zero_le_logHeight₁ (r i),(zero_le_logHeight₁ (z i)).trans (hc i)]
    have hi := hm i
    have hj := hm j
    rw [eq_C_of_natDegree_le_zero hp,eq_C_of_natDegree_le_zero hq,eval_C,eval_C] at hi hj
    have hq0 : Q.coeff 0 = 0 := by
      by_contra h
      exact hij (mul_right_cancel₀ h (hi.symm.trans hj))
    rw [hq0,mul_zero] at hi
    rw [eq_C_of_natDegree_le_zero hp,eq_C_of_natDegree_le_zero hq,hi,hq0,map_zero]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    let f : Fin (n-2) → Fin n := fun i => ⟨i.val+2,by omega⟩
    have hf : StrictMono f := fun i j hij => Nat.add_lt_add_right (Fin.lt_def.mp hij) 2
    have he0 := (zero_le_logHeight₁ (z a)).trans (hc a)
    have small (i j : Fin n) (hij : i < j) :
        32 * (logHeight₁ (r i) + E) < logHeight₁ (r j) := by
      have hw : (32 : ℝ) ≤ 32 ^ (d+1+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
      exact (mul_le_mul_of_nonneg_right hw (add_nonneg (zero_le_logHeight₁ _) he0)).trans_lt
        (hg i j hij)
    have diff (i j : Fin n) (hij : i < j) : r i ≠ r j := by
      intro h
      have hs := small i j hij
      rw [← h] at hs
      linarith only [hs,he0,zero_le_logHeight₁ (r i)]
    have hab := diff a b (by simp [a,b])
    have ha (i : Fin (n-2)) : a < f i := by simp [a,f]
    have hb (i : Fin (n-2)) : b < f i := by simp [b,f]
    let s := fun i => crossStep (z a) (z b) (r a) (r b) (z (f i)) (r (f i))
    have bounds (i : Fin (n-2)) : logHeight₁ (r (f i)) ≤ 4 * logHeight₁ (s i) ∧
        logHeight₁ (s i) ≤ 3 * logHeight₁ (r (f i)) :=
      cross_step_height he (hc a) (hc b) (hc _) (small _ _ (ha i)) (small _ _ (hb i))
        (hz.ne (ha i).ne') (hz.ne (hb i).ne') hab (diff _ _ (hb i)).symm
    obtain ⟨A,B,hA,hB,hstep,hback⟩ := free_pair_step hp hq (hm a) (hm b) hab
    suffices h : A = 0 ∧ B = 0 from hback h.1 h.2
    refine ih (z := z ∘ f) (r := s) (by omega) (hz.comp hf.injective) (fun i => hc (f i))
      ?_ hA hB (fun i => hstep _ _ (hz.ne (ha i).ne') (diff _ _ (hb i)).symm (hm _))
    intro i j hij
    apply gap_drop (by positivity) he0 (zero_le_logHeight₁ _) (bounds i).2 (bounds j).1
    simpa only [pow_succ (32:ℝ) (d+1)] using hg _ _ (hf hij)

end FormalDerivative.Szpiro.FieldProfile.Line
