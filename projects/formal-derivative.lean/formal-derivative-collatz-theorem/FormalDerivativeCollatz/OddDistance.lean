import FormalDerivativeCollatz.ShiftDefects

/-! 对同一奇数轨道上的两个起点，只要求同步比较时不相等。
首返周期中的不同位置也满足此条件。 -/
namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ} {u v : ℕ}

private theorem local_envelope (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (u i : ℕ) :
    2^i * (x (u+i) + 1) ≤ 3^i * (x u + 1) := by
  simpa only [Nat.add_zero] using
    shifted_orbit_envelope (fun j => x (u+j)) (fun j => a (u+j))
      (fun j => by simpa only [← Nat.add_assoc] using h (u+j)) (fun j => ho (u+j)) i i le_rfl

theorem odd_match_height (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (i t : ℕ) (hne : x (u+i) ≠ x (v+i))
    (hw : ∀ j < t, a (u+i+j) = a (v+i+j)) :
    2^(i+t+1) ≤ 3^i * (max (x u) (x v)+1) := by
  have he : branchBlock a (u+i) t = branchBlock a (v+i) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [branchBlock_snoc, branchBlock_snoc, ih (fun j hj => hw j (by omega)), hw t (by omega)]
  have hs : 2^(t+1) ≤ x (u+i)+1 ∨ 2^(t+1) ≤ x (v+i)+1 := by
    by_cases ht : 0 < t
    · rcases lt_or_gt_of_ne hne with hl|hl
      · obtain ⟨hg, hs⟩ := branchBlock_separation x a h ho ht he hl
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)
        exact Or.inr (by omega)
      · obtain ⟨hg, hs⟩ := branchBlock_separation x a h ho ht he.symm hl
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hs)
        exact Or.inl (by omega)
    · obtain ⟨k,hk⟩ := ho (u+i)
      rw [show t = 0 by omega]
      exact Or.inl (by norm_num; omega)
  rw [Nat.add_assoc, pow_add]
  rcases hs with hs|hs
  · exact (Nat.mul_le_mul_left _ hs).trans
      ((local_envelope h ho u i).trans (Nat.mul_le_mul_left _ (by omega)))
  · exact (Nat.mul_le_mul_left _ hs).trans
      ((local_envelope h ho v i).trans (Nat.mul_le_mul_left _ (by omega)))

theorem odd_match_potential (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (i t : ℕ) (hne : x (u+i) ≠ x (v+i))
    (hw : ∀ j < t, a (u+i+j) = a (v+i+j)) :
    runPotential (max (x u) (x v)) (i+t+1) ≤
      runRatio * runPotential (max (x u) (x v)) i := by
  have hr : (2:ℝ) ^ (i+t+1) ≤ 3^i * ((↑(max (x u) (x v)):ℝ)+1) := by
    exact_mod_cast odd_match_height h ho i t hne hw
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  have hg := sub_pos.mpr (Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  unfold runPotential runRatio
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [mul_le_mul_of_nonneg_right hh hg.le]

def oddDistance (a : ℕ → ℕ) (u v r : ℕ) : ℕ :=
  ∑ i ∈ range r, if a (u+i) = a (v+i) then 0 else 1

theorem odd_distance_bound (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hne : ∀ i, x (u+i) ≠ x (v+i)) (r : ℕ) :
    runPotential (max (x u) (x v)) (r+1) ≤
      runRatio ^ (oddDistance a u v r + 1) * runPotential (max (x u) (x v)) 0 := by
  have aux (i t : ℕ) (he : ∀ j < t, a (u+i+j) = a (v+i+j)) :
      runPotential (max (x u) (x v)) (i+t+1) ≤
        runRatio ^ (oddDistance a u v i + 1) * runPotential (max (x u) (x v)) 0 := by
    induction i generalizing t with
    | zero => simpa [oddDistance] using odd_match_potential h ho 0 t (hne 0) he
    | succ i ih =>
      unfold oddDistance
      rw [sum_range_succ]
      by_cases hp : a (u+i) = a (v+i)
      · simp only [hp, ↓reduceIte, Nat.add_zero]
        rw [show i.succ+t+1 = i+(t+1)+1 by omega]
        apply ih (t+1)
        rintro (_|j) hj
        · simpa using hp
        · simpa only [show u+i+j.succ = u+i.succ+j by omega,
            show v+i+j.succ = v+i.succ+j by omega] using he j (by omega)
      · simp only [hp, ↓reduceIte]
        rw [pow_succ', mul_assoc]
        refine (odd_match_potential h ho _ _ (hne i.succ) he).trans ?_
        apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one runRatio_gt_one.le)
        simpa [oddDistance] using ih 0 (by simp)
  simpa using aux r 0 (by simp)

end FormalDerivativeCollatz
