import FormalDerivativeSzpiro.MarkedForwardGrowth

/-! Choose the height gap before the powers, dimensions, nodes and
candidate matrices. No bound on a solution is used to select the points. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K] {δ : ℝ}

theorem forward_amplification_batch (n : ℕ) (hδ : 0 < δ) (hf : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (C E F Λ W : ℝ) :
    ∃ (w : Fin n → K) (x y : Fin n → 𝓞 K), Function.Injective w ∧
      (∀ j, badPoint δ (testReserve K C E F) S (w j) ∧ W < markedHeight (w j) ∧
        boxedPair (w j) (x j) (y j)) ∧
      (∀ j t, j < t → Λ * markedHeight (w j) < δ * markedHeight (w t)) ∧
      ∀ (I A B : Type*) [Fintype I] [Nonempty I] [Fintype B] [DecidableEq B]
        (T d m : ℕ), 0 < T → 0 < m → (d:ℝ) ≤ C*T → Real.log (Fintype.card I) ≤ F*T →
        Fintype.card I * (d+m) < n * (m * Fintype.card B) →
        ∀ (z : Fin n → K), (∀ j, logHeight₁ (z j) ≤ E) →
        ∀ (u : Fin n → A → B → I → K) (a₀ : A),
        (∀ j b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u j a b i) ≤
          Real.exp (lowerLog ((x j : K)^T) ((y j : K)^T) v)) →
        ∀ P, forwardRows d m z u a₀ P →
        ∃ j t, j < t ∧ ∃ c b, ∃ k < m, k ≤ d ∧
          (∑ i, u t a₀ b i * eval (z t) (hasseDeriv k (P j c i))) ≠ 0 ∧
          Λ * (T * markedHeight (w j)) < logHeight (rowCoeffs d (P j c)) := by
  obtain ⟨w,x,y,hi,hw,hgap,_⟩ := boxed_list hδ.le hf hS (testReserve K C E F) W (Λ/δ)
  have gap (j t : Fin n) (hjt : j < t) :
      Λ * markedHeight (w j.val) < δ * markedHeight (w t.val) := by
    have h := hgap j.val t.val hjt
    rw [div_mul_eq_mul_div,div_lt_iff₀ hδ,mul_comm _ δ] at h
    exact h
  refine ⟨fun j => w j.val,fun j => x j.val,fun j => y j.val,hi.comp Fin.val_injective,
    fun j => hw j.val,gap,?_⟩
  intro I A B iI iN iB iD T d m hT hm hd hF hn z hz u a₀ hu P hP
  have hp := forward_marked_price hm hn hT (fun j => (hw j.val).1)
    (fun j => (hw j.val).2.2) hu hP
  obtain ⟨j,t,hjt,c,b,k,hk,hkd,he,hprice⟩ :=
    forward_growth hP hp hz hd hF le_rfl
  have hJ : 0 ≤ joint (w t.val) := by
    unfold joint
    exact finsum_nonneg fun p => by split <;> first | exact le_refl _ | exact weight_nonneg p
  have hs := mul_lt_mul_of_pos_left (gap j t hjt) (by exact_mod_cast hT : (0:ℝ) < T)
  refine ⟨j,t,hjt,c,b,k,hk,hkd,he,?_⟩
  linarith only [hprice,hs,mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) hJ]

end FormalDerivative.Szpiro.FieldProfile.Line
