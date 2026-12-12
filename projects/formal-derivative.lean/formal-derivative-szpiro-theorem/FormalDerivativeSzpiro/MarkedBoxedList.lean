import FormalDerivativeSzpiro.MarkedIntegralBox

/-! Choose the integral representatives once, before the scale. The
same pair controls size at each embedding and the whole local minimum. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

def boxedPair (z : K) (x y : 𝓞 K) : Prop :=
  (x : K) ≠ 0 ∧ (y : K) ≠ 0 ∧ (y : K)/(x : K) = rotate (-z) ∧
    ∀ v : InfinitePlace K, max (v (x : K)) (v (y : K)) ≤ Real.exp (markedHeight z)

theorem boxed_pair_exists {δ B : ℝ} {S : Set K} {z : K} (hz : badPoint δ B S z) :
    ∃ x y : 𝓞 K, boxedPair z x y := by
  have hs : -z+1 ≠ 0 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hz.2.2.1.symm
  obtain ⟨x,y,hx,hy,he,hb⟩ := integral_box (rotate (-z))
    (rotate_regular (neg_ne_zero.mpr hz.2.1) hs).1
  exact ⟨x,y,hx,hy,he,fun v => (hb v).trans (Real.exp_le_exp.mpr (ratio_window hz).2)⟩

theorem boxed_power {z : K} {x y : 𝓞 K} (h : boxedPair z x y)
    (T : ℕ) (v : InfinitePlace K) :
    v ((x : K)^T) ≤ Real.exp (T * markedHeight z) ∧
    v ((y : K)^T) ≤ Real.exp (T * markedHeight z) := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp (h.2.2.2 v)
  rw [map_pow, map_pow, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (v.val.nonneg _) hx T, pow_le_pow_left₀ (v.val.nonneg _) hy T⟩

theorem boxed_saving {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K}
    (hz : badPoint δ B S z) (h : boxedPair z x y) {T : ℕ} (hT : 0 < T) :
    finiteTerms (lowerLog ((x : K)^T) ((y : K)^T)) ∧
    placeSum (lowerLog ((x : K)^T) ((y : K)^T)) + T * (joint z + B) <
      -δ * (T * markedHeight z) := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := bad_alternatives hz
  refine ⟨(lower_power h.1 h.2.1 T).1, ?_⟩
  have hh := (hs T hT).2
  rw [(lower_power hu hv T).2, he] at hh
  rwa [(lower_power h.1 h.2.1 T).2, h.2.2.1]

theorem boxed_list {δ : ℝ} (hd : 0 ≤ δ) (hf : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) :
    ∃ (z : ℕ → K) (x y : ℕ → 𝓞 K), Function.Injective z ∧
      (∀ i, badPoint δ B S (z i) ∧ M < markedHeight (z i) ∧ boxedPair (z i) (x i) (y i)) ∧
      (∀ i j, i < j → b * markedHeight (z i) < markedHeight (z j)) ∧
      ∀ T : ℕ, 0 < T → Function.Injective (fun i => poweredRatio T (z i)) := by
  obtain ⟨z,_,_,hi,hz,hgap,_,hr⟩ := powered_list hd hf hS B M b
  choose x y hxy using fun i => boxed_pair_exists (hz i).1
  exact ⟨z,x,y,hi,fun i => ⟨(hz i).1,(hz i).2,hxy i⟩,hgap,fun T hT => (hr T hT).1⟩

end FormalDerivative.Szpiro.FieldProfile.Line
