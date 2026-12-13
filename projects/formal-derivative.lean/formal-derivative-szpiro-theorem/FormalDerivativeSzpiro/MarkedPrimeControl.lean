import FormalDerivativeSzpiro.MarkedAxisControl

/-! Good control data: the pairs (1,p) have prime ratio. Their
heights can be separated before choosing any positive power. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1200000

theorem prime_height_gaps (D : ℕ) {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    ∃ (p : ℕ → ℕ) (L : ℕ → ℝ), (∀ t, Nat.Prime (p t)) ∧
      StrictMono (fun t => Real.log (p t)) ∧ (∀ t, 0 ≤ L t) ∧
      (∀ t j, j < t → Real.log (p j) + Q ≤ L t) ∧
      ∀ t, D * L t + R < Real.log (p t) - Q := by
  have pick (x : ℝ) : ∃ p : ℕ, p.Prime ∧ x + D*x + R + Q < Real.log p := by
    obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (x + D*x + R + Q))
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes N
    exact ⟨p,hpr,(Real.lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ) < p)).mpr
      (hN.trans_le (Nat.cast_le.mpr hp))⟩
  choose q hq hlog using pick
  let L : ℕ → ℝ := Nat.rec 0 (fun _ x => Real.log (q x) + Q)
  have hl (i : ℕ) : 0 ≤ L i := by
    cases i with
    | zero => exact le_rfl
    | succ j => exact add_nonneg (Real.log_nonneg (by exact_mod_cast (hq (L j)).one_le)) hQ
  have inc (i : ℕ) : L i < Real.log (q (L i)) := by
    linarith only [hlog (L i),hR,hQ,mul_nonneg (Nat.cast_nonneg D) (hl i)]
  have mono : StrictMono L := strictMono_nat_of_lt_succ fun i =>
    (inc i).trans_le (le_add_of_nonneg_right hQ)
  refine ⟨fun t => q (L t),L,fun t => hq _,?_,hl,?_,?_⟩
  · intro i j hij
    exact lt_of_le_of_lt ((le_add_of_nonneg_right hQ).trans
      (show L (i+1) ≤ L j from mono.monotone hij)) (inc j)
  · intro t j hj
    exact mono.monotone (show j+1 ≤ t from hj)
  · intro t
    linarith only [hlog (L t),hl t]

theorem axis_prime_control {S V : Type*} [Fintype V] {n d m : ℕ}
    (ι : S → V) (z : Fin n → V → 𝓞 ℚ) {E : ℝ} (he : 0 ≤ E)
    (hz : ∀ t (v : InfinitePlace ℚ) i, v (z t i : ℚ) ≤ Real.exp E)
    (hn : Fintype.card (MinorSlots V (Fin 2) (d+m+1)) < n) :
    ∃ p : ℕ → ℕ, (∀ t, Nat.Prime (p t)) ∧ StrictMono (fun t => Real.log (p t)) ∧
      ∀ T : ℕ, 0 < T →
        pointPrefixHit ι d m z (fun t => axisColumn 1 (p t.val : 𝓞 ℚ) T) false := by
  let D := Fintype.card (MinorSlots V (Fin 2) (d+m+1))
  let J := Fintype.card (MinorBlock V Unit (m+1))
  let Q := jetCharge ℚ (d+m) E
  let R := |minorOverhead ℚ (D+J)|
  have hQ : 0 ≤ Q := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold Q jetCharge
    positivity
  have hR : 0 ≤ R := abs_nonneg _
  obtain ⟨p,L,hp,hi,hl,ho,hg⟩ := prime_height_gaps D hQ hR
  refine ⟨p,hp,hi,fun T ht => ?_⟩
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have heq (i : ℕ) : logHeight₁ (((p i : 𝓞 ℚ) : ℚ) / ((1 : 𝓞 ℚ) : ℚ)) =
      Real.log (p i) := by
    let _ : NeZero (p i) := ⟨(hp i).ne_zero⟩
    simp [Rat.logHeight₁_natCast]
  apply axis_height_control ι z he hz hn (fun _ => 1) (fun t => (p t.val : 𝓞 ℚ))
    (fun _ => by simp) (fun t => by simp [(hp t.val).ne_zero]) T
    (fun t => T * L t.val) (fun t => mul_nonneg (Nat.cast_nonneg _) (hl _))
  · intro t j h
    rw [heq]
    have h' := mul_le_mul_of_nonneg_left (ho t.val j.val h) (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    change (T:ℝ) * Real.log (p j.val) + Q ≤ T * L t.val
    linarith only [h',le_mul_of_one_le_left hQ ht']
  · intro _ _ t
    rw [heq]
    change (D:ℝ) * (T * L t.val) + R < T * Real.log (p t.val) - Q
    linarith only [mul_lt_mul_of_pos_left (hg t.val) (by positivity : (0:ℝ) < T),
      le_mul_of_one_le_left hQ ht',le_mul_of_one_le_left hR ht']

end FormalDerivative.Szpiro.FieldProfile.Line
