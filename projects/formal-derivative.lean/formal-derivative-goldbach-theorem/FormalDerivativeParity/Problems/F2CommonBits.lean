import FormalDerivativeParity.Problems.F2AdjacentCount

/-!
# Common translations on an original binary Goldbach layer

A scalar coordinate of each signed reading suffices. The second coordinate and
the opposite orientation follow by linearity and exchange of the two readings.
-/

namespace FormalDerivativeParity.F2CommonBits

open Polynomial F2Leading
open scoped Classical
noncomputable section

local notation "R" => (ZMod 2)[X]
variable {layer : ℕ → Finset R} {H U : R} {m : ℕ}

def corr (L : Finset R) (H : R) (f g : R → ℝ) : ℝ :=
  ∑ P ∈ L, f P * g (P + H)

def step (U : R) (f : R → ℝ) (P : R) : ℝ := (f P + f (P + U)) / 2

def diff (U : R) (f : R → ℝ) (P : R) : ℝ := f P - f (P + U)

def bits (f : R → ℝ) : ℕ → R → ℝ
  | 0 => f
  | j + 1 => step (X ^ j) (bits f j)

private theorem twice (P U : R) : P + U + U = P := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem translate (hl : IsMonicLayer layer) (hu : U.natDegree < m) (a : R → ℝ) :
    ∑ P ∈ layer m, a (P + U) = ∑ P ∈ layer m, a P := by
  have perm (P : R) (hp : P ∈ layer m) : P + U ∈ layer m := by
    obtain ⟨hm, hd⟩ := hl.mp hp
    have lt : U.natDegree < P.natDegree := hd.symm ▸ hu
    exact hl.mpr ⟨hm.add_of_left (degree_lt_degree lt),
      (natDegree_add_eq_left_of_natDegree_lt lt).trans hd⟩
  exact Finset.sum_nbij' (· + U) (· + U) perm perm
    (fun P _ => twice P U) (fun P _ => twice P U) (fun _ _ => rfl)

theorem split_corr (hl : IsMonicLayer layer) (hu : U.natDegree < m)
    (H : R) (f g : R → ℝ) :
    corr (layer m) H f g - corr (layer m) H (step U f) (step U g) =
      corr (layer m) H (diff U f) (diff U g) / 4 := by
  have aux := translate hl hu (fun P => f P * g (P + H))
  simp only [add_right_comm _ U H] at aux
  unfold corr step diff
  have e (P : R) :
      (f P + f (P + U)) / 2 * ((g (P + H) + g (P + H + U)) / 2) +
      (f P - f (P + U)) * (g (P + H) - g (P + H + U)) / 4 =
      (f P * g (P + H) + f (P + U) * g (P + H + U)) / 2 := by ring
  have t := Finset.sum_congr (s₁ := layer m) rfl (fun P _ => e P)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, aux] at t
  linarith

def level (L : Finset R) (H : R) (f g : R → ℝ) (j : ℕ) : ℝ :=
  corr L H (diff (X ^ j) (bits f j)) (diff (X ^ j) (bits g j)) / 4

theorem telescope (hl : IsMonicLayer layer) (H : R) (f g : R → ℝ)
    {w : ℕ} (hw : w ≤ m) :
    ∑ j ∈ Finset.range w, level (layer m) H f g j =
      corr (layer m) H f g - corr (layer m) H (bits f w) (bits g w) := by
  let c := fun j => corr (layer m) H (bits f j) (bits g j)
  calc
    _ = ∑ j ∈ Finset.range w, (c j - c (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : (X ^ j : R).natDegree < m := by
        rw [natDegree_X_pow]
        exact lt_of_lt_of_le (Finset.mem_range.mp hj) hw
      exact (split_corr hl h H (bits f j) (bits g j)).symm
    _ = _ := Finset.sum_range_sub' c w

/-- The same pair of functions is kept when the cross term has target H + U. -/
theorem step_corr (hl : IsMonicLayer layer) (hu : U.natDegree < m)
    (H : R) (f g : R → ℝ) :
    corr (layer m) H (step U f) (step U g) =
      (corr (layer m) H f g + corr (layer m) (H + U) f g) / 2 := by
  let a := fun P => f P * (g (P + H) + g (P + (H + U)))
  have t := translate hl hu a
  have e (P : R) :
      step U f P * step U g (P + H) = (a P + a (P + U)) / 4 := by
    have e₁ : P + U + H = P + H + U := add_right_comm _ _ _
    have e₂ : P + U + (H + U) = P + H := by
      rw [← add_assoc, e₁, twice]
    dsimp only [a, step]
    rw [e₁, e₂, ← add_assoc P H U]
    ring
  unfold corr
  simp_rw [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, t]
  dsimp only [a]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- Both readings vanish outside the coprime positions of the original target. -/
def Supported (H : R) (f : R → ℝ) : Prop :=
  ∀ P, ¬IsCoprime P H → f P = 0

private theorem unit_eval {P : R} (ha : GoldbachLocallyAdmissible H)
    (hp : IsCoprime P H) (x : ZMod 2) : P.eval x = 1 := by
  have hx := (f2_locallyAdmissible_iff H).mp ha x
  have hn : P.eval x ≠ 0 :=
    (hp.map (evalRingHom x)).ne_zero_or_ne_zero.resolve_right (not_not.mpr hx)
  exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn

variable {f g : R → ℝ}

/-- These polynomials vanish at both rational points. -/
def axis (j : ℕ) : R := X ^ (j+2) + X

theorem axis_eval (j : ℕ) (x : ZMod 2) : (axis j).eval x = 0 := by
  rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) x with rfl | rfl
  · simp [axis, pow_succ]
  · simp [axis, CharTwo.add_self_eq_zero]

theorem axis_lt {j : ℕ} (h : j + 2 < m) : (axis j).natDegree < m := by
  unfold axis
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [natDegree_X_pow, natDegree_X]
  omega

def kernelBits (f : R → ℝ) : ℕ → R → ℝ
  | 0 => f
  | j + 1 => step (axis j) (kernelBits f j)

private theorem step_comm (U V : R) (a : R → ℝ) :
    step U (step V a) = step V (step U a) := by
  funext P
  simp only [step, add_right_comm P U V]
  ring

theorem bits_eq (f : R → ℝ) (j : ℕ) :
    bits f (j+2) = bits (kernelBits f j) 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step (X ^ (j+2)) (bits f (j+2)) = bits (step (axis j) (kernelBits f j)) 2
    rw [ih]
    simp only [bits, pow_one, pow_zero]
    rw [step_comm 1 (axis j), step_comm X (axis j)]
    generalize step 1 (kernelBits f j) = a
    funext P
    simp only [axis, step, ← add_assoc, twice]
    ring

def UnitValues (a : R → ℝ) : Prop :=
  ∀ P, a P ≠ 0 → ∀ x : ZMod 2, P.eval x = 1

theorem unit_support (ha : GoldbachLocallyAdmissible H) (hf : Supported H f) :
    UnitValues f := by
  intro P h x
  exact unit_eval ha (by by_contra h'; exact h (hf _ h')) x

theorem kernel_units (hf : UnitValues f) (j : ℕ) : UnitValues (kernelBits f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro P h x
    by_cases hn : kernelBits f j P = 0
    · have ht : kernelBits f j (P + axis j) ≠ 0 := by
        intro hz
        exact h (by simp [kernelBits, step, hn, hz])
      simpa only [eval_add, axis_eval, add_zero] using ih _ ht x
    · exact ih _ hn x

theorem units_cross_zero (ha : GoldbachLocallyAdmissible H)
    (hf : UnitValues f) (hg : UnitValues g) (L : Finset R)
    (x : ZMod 2) (hu : U.eval x = 1) :
    corr L (H + U) f g = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  by_cases hp : f P = 0
  · rw [hp, zero_mul]
  · have hn : g (P + (H + U)) = 0 := by
      by_contra h
      have ht := hg _ h x
      rw [eval_add, eval_add, hf _ hp x, (f2_locallyAdmissible_iff H).mp ha x,
        hu, zero_add, CharTwo.add_self_eq_zero] at ht
      exact zero_ne_one ht
    rw [hn, mul_zero]

theorem units_first_two (hl : IsMonicLayer layer) (hm : 2 ≤ m)
    (ha : GoldbachLocallyAdmissible H) (hf : UnitValues f) (hg : UnitValues g) :
    corr (layer m) H (bits f 1) (bits g 1) = corr (layer m) H f g / 2 ∧
    corr (layer m) H (bits f 2) (bits g 2) = corr (layer m) H f g / 4 := by
  have h₀ : (1 : R).natDegree < m := by rw [natDegree_one]; omega
  have h₁ : (X : R).natDegree < m := by rw [natDegree_X]; omega
  have e₀ : corr (layer m) H (bits f 1) (bits g 1) = corr (layer m) H f g / 2 := by
    simp only [bits, pow_zero]
    rw [step_corr hl h₀, units_cross_zero ha hf hg _ 0 (by simp), add_zero]
  refine ⟨e₀, ?_⟩
  change corr _ _ (step (X ^ 1) (bits f 1)) (step (X ^ 1) (bits g 1)) = _
  rw [pow_one, step_corr hl h₁, e₀]
  simp only [bits, pow_zero]
  rw [step_corr hl h₀, units_cross_zero ha hf hg _ 1 (by simp), add_assoc H X 1,
    units_cross_zero ha hf hg _ 0 (by simp)]
  ring

theorem first_two (hl : IsMonicLayer layer) (hm : 2 ≤ m)
    (ha : GoldbachLocallyAdmissible H) (hf : Supported H f) (hg : Supported H g) :
    corr (layer m) H (bits f 1) (bits g 1) = corr (layer m) H f g / 2 ∧
    corr (layer m) H (bits f 2) (bits g 2) = corr (layer m) H f g / 4 :=
  units_first_two hl hm ha (unit_support ha hf) (unit_support ha hg)

theorem kernel_corr (hl : IsMonicLayer layer) (hm : 2 ≤ m)
    (ha : GoldbachLocallyAdmissible H) (hf : Supported H f) (hg : Supported H g) (j : ℕ) :
    corr (layer m) H (bits f (j+2)) (bits g (j+2)) =
      corr (layer m) H (kernelBits f j) (kernelBits g j) / 4 := by
  rw [bits_eq f j, bits_eq g j]
  exact (units_first_two hl hm ha (kernel_units (unit_support ha hf) j)
    (kernel_units (unit_support ha hg) j)).2

def kernelLevel (L : Finset R) (H : R) (f g : R → ℝ) (j : ℕ) : ℝ :=
  corr L H (diff (axis j) (kernelBits f j)) (diff (axis j) (kernelBits g j)) / 4

theorem level_scale (hl : IsMonicLayer layer) {j : ℕ} (hj : j + 2 < m)
    (ha : GoldbachLocallyAdmissible H) (hf : Supported H f) (hg : Supported H g) :
    level (layer m) H f g (j+2) = kernelLevel (layer m) H f g j / 4 := by
  have hm : 2 ≤ m := by omega
  have h : (X ^ (j + 2) : R).natDegree < m := by simpa using hj
  have e := split_corr hl h H (bits f (j+2)) (bits g (j+2))
  change corr _ _ _ _ - corr (layer m) H (bits f (j+1+2)) (bits g (j+1+2)) =
      level (layer m) H f g (j+2) at e
  rw [← e, kernel_corr hl hm ha hf hg j, kernel_corr hl hm ha hf hg (j+1)]
  unfold kernelLevel
  rw [← split_corr hl (axis_lt hj) H (kernelBits f j) (kernelBits g j)]
  simp only [kernelBits]
  ring

theorem kernel_telescope (hl : IsMonicLayer layer) {w : ℕ} (hw : w + 2 ≤ m)
    (ha : GoldbachLocallyAdmissible H) (hf : Supported H f) (hg : Supported H g) :
    ∑ j ∈ Finset.range w, kernelLevel (layer m) H f g j =
      corr (layer m) H f g - 4 * corr (layer m) H (bits f (w+2)) (bits g (w+2)) := by
  let c := fun j => corr (layer m) H (kernelBits f j) (kernelBits g j)
  calc
    _ = ∑ j ∈ Finset.range w, (c j - c (j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : j + 2 < m := by have := Finset.mem_range.mp hj; omega
      exact (split_corr hl (axis_lt h) H (kernelBits f j) (kernelBits g j)).symm
    _ = _ := by
      rw [Finset.sum_range_sub' c w, kernel_corr hl (by omega) ha hf hg w]
      dsimp [c, kernelBits]
      ring

end

end FormalDerivativeParity.F2CommonBits
