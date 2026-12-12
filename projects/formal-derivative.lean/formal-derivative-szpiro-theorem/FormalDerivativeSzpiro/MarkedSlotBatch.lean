import FormalDerivativeSzpiro.MarkedSlotScale

/-! The local saving and the translated slot constraint apply to the
same alternative columns, without rescaling the nodes at each power. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Filter Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem slot_boxed_batch (I : Type*) {δ : ℝ} (hd : 0 ≤ δ) (hf : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) (hn : 2 ≤ n) {C ρ l : ℝ} (hc : 0 ≤ C)
    (hgap : 2*C < n*(ρ-l)) :
    ∃ (w : Fin n → K) (u : 𝓞 K) (z x y : Fin n → 𝓞 K),
      (u : K) ≠ 0 ∧ Function.Injective z ∧
      (∀ i, (z i : K) = (u : K)*w i ∧ badPoint δ B S (w i) ∧ M < markedHeight (w i) ∧
        boxedPair (w i) (x i) (y i)) ∧
      (∀ i j, i < j → b * markedHeight (w i) < markedHeight (w j)) ∧
      (∀ i, x i * (u - z i) = y i * z i) ∧
      ∀ᶠ T : ℕ in atTop, slotFloor I z x y C ρ l T ∧
        ∀ i, finiteTerms (lowerLog ((x i : K)^T) ((y i : K)^T)) ∧
          placeSum (lowerLog ((x i : K)^T) ((y i : K)^T)) + T * (joint (w i) + B) <
            -δ * (T * markedHeight (w i)) := by
  obtain ⟨w,u,z,x,y,hu,hzi,hw,hs,he,hg,_⟩ :=
    free_boxed_batch (n := n) (d := 0) hd hf hS B M b (by omega)
  have hz : Function.Injective z := fun _ _ h => hzi (congrArg (fun a : 𝓞 K => (a : K)) h)
  have hr : StrictMono (fun j => logHeight₁ ((y j : K)/(x j : K))) := by
    intro i j hij
    have hh := hg i j hij
    rw [pow_one] at hh
    exact lt_of_le_of_lt (le_mul_of_one_le_left (zero_le_logHeight₁ _) (by norm_num)) hh
  refine ⟨w,u,z,x,y,hu,hz,hw,hs,he,?_⟩
  filter_upwards [slot_scale_loss I hn hc hgap hz (fun j => (hw j).2.2.2.1) hr,
    eventually_gt_atTop 0] with T hT ht
  exact ⟨hT,fun i => boxed_saving (hw i).2.1 (hw i).2.2.2 ht⟩

end FormalDerivative.Szpiro.FieldProfile.Line
