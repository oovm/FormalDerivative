import FormalDerivativeSzpiro.MarkedFreePrimes
import FormalDerivativeSzpiro.MarkedBoxedList

/-! The nodes and boxed alternatives are fixed together before
the power. Clearing the node denominators leaves the alternatives intact. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Height NumberField Filter
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {n d : ℕ}

theorem free_boxed_batch {δ : ℝ} (hd : 0 ≤ δ) (hf : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) (hn : 2*d+2 ≤ n) :
    ∃ (w : Fin n → K) (u : 𝓞 K) (z x y : Fin n → 𝓞 K),
      (u : K) ≠ 0 ∧ Function.Injective (fun i => (z i : K)) ∧
      (∀ i, (z i : K) = (u : K) * w i ∧ badPoint δ B S (w i) ∧ M < markedHeight (w i) ∧
        boxedPair (w i) (x i) (y i)) ∧
      (∀ i j, i < j → b * markedHeight (w i) < markedHeight (w j)) ∧
      (∀ i, x i * (u - z i) = y i * z i) ∧
      (∀ i j, i < j → 32^(d+1) * logHeight₁ ((y i : K)/(x i : K)) <
        logHeight₁ ((y j : K)/(x j : K))) ∧
      ∀ᶠ T : ℕ in atTop, freeJetFloor d z (fun i => x i ^ T) (fun i => y i ^ T) := by
  let L : ℝ := 32^(d+1)
  obtain ⟨a,X,Y,hi,ha,hgap,_⟩ := boxed_list hd hf hS B (max M (max 0 (archError K)))
    (max b (L+1))
  let w : Fin n → K := fun i => a i
  let x : Fin n → 𝓞 K := fun i => X i
  let y : Fin n → 𝓞 K := fun i => Y i
  obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ w
  choose z hz using hu
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero u.property)
  have he (i) : (z i : K) = ((u : 𝓞 K) : K) * w i := by
    simpa only [Algebra.smul_def] using hz i
  have hzi : Function.Injective (fun i => (z i : K)) := by
    intro i j h
    change (z i : K) = (z j : K) at h
    rw [he,he] at h
    exact Fin.ext (hi (mul_left_cancel₀ hu0 h))
  have h0 (i : Fin n) := (max_lt_iff.mp (max_lt_iff.mp (ha i).2.1).2).1
  have hxy (i) : boxedPair (w i) (x i) (y i) := (ha i).2.2
  have hg (i j : Fin n) (hij : i < j) :
      L * logHeight₁ ((y i : K)/(x i : K)) < logHeight₁ ((y j : K)/(x j : K)) := by
    rw [(hxy i).2.2.1,(hxy j).2.2.1]
    have hs := (mul_le_mul_of_nonneg_right (le_max_right b (L+1)) (h0 i).le).trans_lt
      (hgap i j hij)
    have hc := (max_lt_iff.mp (max_lt_iff.mp (ha i).2.1).2).2
    apply (mul_le_mul_of_nonneg_left (ratio_window (ha i).1).2 (show 0 ≤ L by positivity)).trans_lt
    exact lt_of_lt_of_le (by linarith only [hs,hc]) (ratio_window (ha j).1).1
  refine ⟨w,u,z,x,y,hu0,hzi,fun i => ⟨he i,(ha i).1,(max_lt_iff.mp (ha i).2.1).1,hxy i⟩,
    fun i j hij => (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 i).le).trans_lt
      (hgap i j hij),?_,hg,free_power_cutoff hn hzi (fun i => (hxy i).1) hg⟩
  intro i
  have hwi : w i ≠ 0 := (ha i).1.2.1
  have hr := (hxy i).2.2.1
  rw [rotate,neg_div_neg_eq] at hr
  have hr' := (div_eq_div_iff (hxy i).1 hwi).mp hr
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_sub,map_mul]
  change (x i : K) * (((u : 𝓞 K) : K) - (z i : K)) = (y i : K) * (z i : K)
  rw [he]
  linear_combination -((u : 𝓞 K) : K) * hr'

end FormalDerivative.Szpiro.FieldProfile.Line
