import FormalDerivativeCollatz.CoupledAccount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
variable {U : Gap → ℝ}

def budget (U : Gap → ℝ) (H : ℕ) (s : Gap) : ℝ :=
  account H s + (22*((H:ℝ)+1)+1)*U s

theorem budget_bounds (hu : Reserve U) (H : ℕ) (s : Gap) :
    0 ≤ budget U H s ∧ budget U H s ≤ 45*((H:ℝ)+1)*U s := by
  have hs := hu.lower s
  have hn : 0 ≤ U s := (Nat.cast_nonneg _).trans hs
  have hb : (account H s:ℝ) ≤ 22*((H:ℝ)+1)*s.1 := by exact_mod_cast account_bound H s
  unfold budget
  constructor
  · positivity
  linarith only [hb,hn,mul_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) hn,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 22*((H:ℝ)+1))]

theorem budget_drop (hu : Reserve U) {H : ℕ} (hp : 0 < H) (s : Gap) :
    budget U H (left s) + budget U H (right s) + 2*survival 0 s ≤
      2*budget U H s + 2*(U s / H) := by
  have hnn : 0 ≤ U s / H := div_nonneg ((Nat.cast_nonneg _).trans (hu.lower s))
    (Nat.cast_nonneg _)
  have hD := mul_le_mul_of_nonneg_left (hu.drop s)
    (by positivity : (0:ℝ) ≤ 22*((H:ℝ)+1)+1)
  obtain ⟨d,e⟩ := s
  cases d with
  | zero =>
    by_cases he : e = 0
    · subst e
      rw [show left (0,0) = (0,0) by decide,show right (0,0) = (0,0) by decide,survival_zero]
      linarith only [hnn]
    have aux (t : Gap) (ht : t.1 ≤ 1) : (account H t:ℝ) ≤ 22*((H:ℝ)+1) := by
      exact_mod_cast (account_bound H t).trans (by simpa using Nat.mul_le_mul_left (22*(H+1)) ht)
    have hl := aux (left (0,e)) (by simp [left]; split <;> simp)
    have hr := aux (right (0,e)) (by simp [right]; split <;> simp)
    have h := mul_le_mul_of_nonneg_left (hu.zero e he)
      (by positivity : (0:ℝ) ≤ 22*((H:ℝ)+1)+1)
    unfold budget
    linarith only [hl,hr,h,hnn,(survival_bounds 0 (0,e)).2,
      Nat.cast_nonneg (account H (0,e)) (α := ℝ)]
  | succ d =>
    have hd := account_drop H d e
    have hh := (survival_bounds 0 (d+1,e)).2
    unfold budget
    by_cases h : d+1 < H
    · rw [if_pos h] at hd
      have hd' : (account H (left (d+1,e)):ℝ) + account H (right (d+1,e)) + 2 ≤
          2*(account H (d+1,e):ℝ) := by exact_mod_cast hd
      linarith only [hd',hD,hh,hnn]
    · rw [if_neg h,add_zero] at hd
      have hd' : (account H (left (d+1,e)):ℝ) + account H (right (d+1,e)) ≤
          2*(account H (d+1,e):ℝ) := by exact_mod_cast hd
      have hge : 1 ≤ U (d+1,e) / H := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < H),one_mul]
        exact (show (H:ℝ) ≤ ↑(d+1:ℕ) by exact_mod_cast le_of_not_gt h).trans (hu.lower _)
      linarith only [hd',hD,hh,hge]

theorem visit_bound (hu : Reserve U) {H : ℕ} (hp : 0 < H) (n : ℕ) (s : Gap) :
    visits n s ≤ budget U H s + n*(U s / H) := by
  induction n generalizing s with
  | zero => simpa [visits] using (budget_bounds hu H s).1
  | succ n ih =>
    have he : visits (n+1) s = visits n s + survival n s := sum_range_succ _ _
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hu.drop s) (Nat.cast_nonneg H : (0:ℝ) ≤ H))
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [add_div,mul_div_assoc] at h
    rw [he,Nat.cast_succ]
    linarith only [visits_drop n s,ih (left s),ih (right s),budget_drop hu hp s,h]

theorem visits_sqrt (hu : Reserve U) (k : ℕ) (s : Gap) :
    visits k s ≤ 136 * Real.sqrt k * U s := by
  by_cases hz : k = 0
  · subst k; simp [visits]
  have hu0 := (Nat.cast_nonneg _).trans (hu.lower s)
  let H := k.sqrt+1
  have hp : 0 < H := Nat.succ_pos _
  have h1 : (1:ℝ) ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ k by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have h2 : (H:ℝ)+1 ≤ 3*Real.sqrt k := by
    have h : (k.sqrt:ℝ) ≤ Real.sqrt k :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by
        rw [sq]; exact_mod_cast Nat.sqrt_le k)
    unfold H
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have h3 : (k:ℝ)/H ≤ Real.sqrt k := by
    have hh : Real.sqrt k ≤ (H:ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,by rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt k).le⟩
    rw [div_le_iff₀ (by positivity : (0:ℝ) < H)]
    exact (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm.le.trans
      (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  have hv := visit_bound hu hp k s
  rw [← mul_div_assoc,mul_comm (k:ℝ),mul_div_assoc] at hv
  linarith only [hv,(budget_bounds hu H s).2,mul_le_mul_of_nonneg_right h2 hu0,
    mul_le_mul_of_nonneg_left h3 hu0]

theorem survival_upper (hu : Reserve U) (k : ℕ) (s : Gap) :
    Real.sqrt k * survival k s ≤ 136 * U s := by
  by_cases hz : k = 0
  · subst k
    simpa using mul_nonneg (show (0:ℝ) ≤ 136 by norm_num)
      ((Nat.cast_nonneg _).trans (hu.lower s))
  have hl : (k:ℝ)*survival k s ≤ visits k s := by
    simpa [visits] using (sum_le_sum (s := range k) (f := fun _ => survival k s)
      (g := fun j => survival j s) fun j hj => survival_antitone s (mem_range.mp hj).le)
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt k by positivity)
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg k)]
  linarith only [hl,visits_sqrt hu k s]

end

end FormalDerivativeCollatz.Coupling
