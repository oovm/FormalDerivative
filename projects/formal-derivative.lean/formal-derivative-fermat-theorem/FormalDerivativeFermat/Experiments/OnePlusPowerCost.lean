import FormalDerivativeFermat.Experiments.SmallRadicalCost
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Multiplicity

/-! Minimum admissible input cost for the integer triple `1 + 2^m = c`. -/

namespace FormalDerivative.OnePlusPowerCost

open scoped BigOperators

def target (m : ℕ) : ℕ := 2 ^ m + 1
def slope (m : ℕ) : ℕ := m * 2 ^ (m - 1)
def coeff (c p : ℕ) : ℕ := c / p * c.factorization p
def content (c : ℕ) : ℕ := c.primeFactors.gcd (coeff c)
def step (m : ℕ) : ℕ := content (target m) / (content (target m)).gcd (slope m)

private abbrev b (m : ℕ) : NatPos := ⟨2 ^ m, by positivity⟩
private abbrev c (m : ℕ) : NatPos := ⟨target m, by unfold target; positivity⟩

def Balanced (m : ℕ) (w : ℕ → ℤ) : Prop :=
  weightedArithmeticDerivative w (c m) =
    weightedArithmeticDerivative w 1 + weightedArithmeticDerivative w (b m)

def Admissible (m : ℕ) (w : ℕ → ℤ) : Prop :=
  Balanced m w ∧ (1 : ℤ) * weightedArithmeticDerivative w (b m) -
    (2 : ℤ)^m * weightedArithmeticDerivative w 1 ≠ 0

noncomputable def inputCost (m : ℕ) (w : ℕ → ℤ) : ℕ :=
  weightedLogSize w 1 + weightedLogSize w (2^m)

private theorem gcd_witness (s : Finset ℕ) (a : ℕ → ℕ) :
    ∃ w : ℕ → ℤ, ∑ i ∈ s, (a i : ℤ) * w i = ↑(s.gcd a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨v, hv⟩ := ih
    let g := s.gcd a
    refine ⟨fun i => if i = j then Nat.gcdA (a j) g else v i * Nat.gcdB (a j) g, ?_⟩
    rw [Finset.sum_insert hj, Finset.gcd_insert]
    simp only [↓reduceIte]
    have hs : (∑ i ∈ s, (a i : ℤ) * (if i = j then Nat.gcdA (a j) g else v i * Nat.gcdB (a j) g)) =
        (∑ i ∈ s, (a i : ℤ) * v i) * Nat.gcdB (a j) g := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hij, mul_assoc]
    rw [hs, hv]
    exact (Nat.gcd_eq_gcd_ab (a j) g).symm

private theorem derivative_sum (w : ℕ → ℤ) (x : NatPos) :
    weightedArithmeticDerivative w x = ∑ p ∈ x.val.primeFactors, (coeff x.val p : ℤ) * w p := by
  unfold weightedArithmeticDerivative coeff
  simp only [Nat.support_factorization, Nat.cast_mul, Int.natCast_ediv]

private theorem derivative_pow (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    weightedArithmeticDerivative w (b m) = (slope m : ℤ) * w 2 := by
  simpa [slope] using weightedArithmeticDerivative_prime_pow w Nat.prime_two hm

private theorem two_outside {m : ℕ} (hm : 0 < m) : 2 ∉ (target m).primeFactors := by
  rcases m with _ | m
  · omega
  · intro h
    have hd := (Nat.mem_primeFactors.mp h).2.1
    simp [target, pow_succ] at hd
    omega

theorem balanced_iff (m : ℕ) (hm : 0 < m) (t : ℤ) :
    (∃ w, w 2 = t ∧ Balanced m w) ↔ (content (target m) : ℤ) ∣ (slope m : ℤ) * t := by
  classical
  let s := (target m).primeFactors
  let a := coeff (target m)
  have hbal (w : ℕ → ℤ) : Balanced m w ↔
      ∑ p ∈ s, (a p : ℤ) * w p = (slope m : ℤ) * w 2 := by
    simp [Balanced, derivative_sum w (c m), derivative_pow m hm w, s, a]
  constructor
  · rintro ⟨w, rfl, hw⟩
    rw [← (hbal w).mp hw]
    apply Finset.dvd_sum
    intro p hp
    exact dvd_mul_of_dvd_left (by exact_mod_cast (Finset.gcd_dvd hp : s.gcd a ∣ a p)) _
  · rintro ⟨z, hz⟩
    obtain ⟨v, hv⟩ := gcd_witness s a
    let w : ℕ → ℤ := fun i => if i = 2 then t else v i * z
    have h2 : w 2 = t := by simp [w]
    refine ⟨w, h2, (hbal w).mpr ?_⟩
    rw [h2, hz, ← show ↑(s.gcd a) = (content (target m) : ℤ) from rfl, ← hv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ≠ 2 := fun h => two_outside hm (h ▸ hi)
    simp [w, hn, mul_assoc]

private theorem content_pos {x : ℕ} (hx : 1 < x) : 0 < content x := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  have hn : x ≠ 0 := by omega
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have hpos : 0 < coeff x p := Nat.mul_pos
    (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos) (hp.factorization_pos_of_dvd hn hd)
  exact Nat.pos_of_ne_zero fun h => (Nat.ne_of_gt hpos) (Finset.gcd_eq_zero_iff.mp h p hmem)

private theorem cancel_content {g a t : ℕ} (hg : 0 < g) :
    g ∣ a * t ↔ g / g.gcd a ∣ t := by
  let d := g.gcd a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a hg
  have h1 : d * (g / d) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : (g / d).Coprime (a / d) := Nat.coprime_div_gcd_div_gcd hd
  change g ∣ a * t ↔ g / d ∣ t
  constructor
  · intro h
    apply hcop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rwa [h1, ← mul_assoc, h2]
  · intro h
    rw [← h1, ← h2, mul_assoc]
    exact Nat.mul_dvd_mul_left d (dvd_mul_of_dvd_right h _)

private theorem target_content_pos (m : ℕ) : 0 < content (target m) :=
  content_pos (Nat.succ_lt_succ (pow_pos (by decide : 0 < (2:ℕ)) m))

theorem admissible_iff (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    Admissible m w ↔ Balanced m w ∧ w 2 ≠ 0 := by
  have hs : slope m ≠ 0 := Nat.mul_ne_zero hm.ne' (pow_ne_zero _ (by decide))
  simp [Admissible, derivative_pow m hm, hs]

private theorem cost_eq (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    inputCost m w = m * (w 2).natAbs := by
  simp [inputCost, weightedLogSize_prime_pow w Nat.prime_two hm]

/-- Exact minimum: membership supplies a single balanced, nondegenerate witness;
the lower bound quantifies over all such weights. -/
theorem minimum_inputCost (m : ℕ) (hm : 0 < m) :
    IsLeast {h : ℕ | ∃ w, Admissible m w ∧ inputCost m w = h} (m * step m) := by
  let g := content (target m)
  let a := slope m
  have hg : 0 < g := target_content_pos m
  have ht : 0 < step m := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hg)
  constructor
  · have hd : g ∣ a * step m := (cancel_content hg).mpr (dvd_refl _)
    have hd' : (g : ℤ) ∣ (a : ℤ) * (step m : ℤ) := by exact_mod_cast hd
    obtain ⟨w, hw, hb⟩ := (balanced_iff m hm _).mpr hd'
    refine ⟨w, (admissible_iff m hm w).mpr ⟨hb, ?_⟩, ?_⟩
    · rw [hw]; exact_mod_cast ht.ne'
    · simp [cost_eq m hm w, hw]
  · rintro h ⟨w, hw, rfl⟩
    obtain ⟨hb, hn⟩ := (admissible_iff m hm w).mp hw
    have hd := (balanced_iff m hm (w 2)).mp ⟨w, rfl, hb⟩
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    simp only [Int.natAbs_natCast, Int.natAbs_mul] at hd'
    rw [cost_eq m hm w]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ((cancel_content hg).mp hd'))

/-- Use the actual minimizing weight in the project's integer abc inequality. -/
theorem target_le_radical_mul_minimum (m : ℕ) (hm : 0 < m) :
    target m ≤ UniqueFactorizationMonoid.radical (2^m * target m) * (m * step m) := by
  obtain ⟨w, hw, hcost⟩ := (minimum_inputCost m hm).1
  have hcop : (2^m).Coprime (target m) := by simp [target]
  have h := abc_le_radical_mul_weightedLogSize (w := w)
    (a := (1 : NatPos)) (b := b m) (c := c m) (Nat.coprime_one_left _) hcop
    (by change 2^m+1 = 1+2^m; omega) hw.1 hw.2
  have hbv : (↑(b m) : ℕ) = 2^m := rfl
  have hcv : (↑(c m) : ℕ) = target m := rfl
  have hr : ↑(1 : NatPos) * ↑(b m) * ↑(c m) = 2^m * target m := by
    rw [hbv, hcv, show ((1 : NatPos) : ℕ) = 1 from rfl, one_mul]
  have hs : weightedLogSize w ↑(1 : NatPos) + weightedLogSize w ↑(b m) = m * step m := by
    rw [hbv]
    show inputCost m w = _
    exact hcost
  rw [hr, hs] at h
  exact h

theorem minimum_513 :
    IsLeast {h : ℕ | ∃ w, Admissible (3^2) w ∧ inputCost (3^2) w = h} 27 := by
  have hc : 3^2 * step (3^2) = 27 := by decide +kernel
  rw [← hc]
  exact minimum_inputCost _ (by decide)

private theorem three_prime : Nat.Prime 3 := by decide

/-- LTE on the specified family; no factorization oracle is assumed. -/
theorem valuation_three (k : ℕ) : (target (3^k)).factorization 3 = k+1 := by
  let : Fact (Nat.Prime 3) := ⟨three_prime⟩
  have ho : Odd (3:ℕ) := by decide
  have h := Nat.multiplicity_pow_add_pow (x := 2) (y := 1) ho (by decide)
    (by decide) (ho.pow (n := k))
  rw [← Nat.factorization_def _ three_prime, ← Nat.factorization_def _ three_prime,
    ← Nat.factorization_def _ three_prime] at h
  simpa [target, three_prime.factorization_pow, Nat.Prime.factorization_self three_prime,
    Nat.add_comm] using h

/-- On the infinite progression 3 ∣ k+1, balancing forces an additional factor
of three in the input weight. -/
theorem three_dvd_weight {k : ℕ} (hk : 3 ∣ k+1) (w : ℕ → ℤ)
    (hb : Balanced (3^k) w) : (3:ℤ) ∣ w 2 := by
  let x := target (3^k)
  have hx : x ≠ 0 := Nat.succ_ne_zero _
  have hv : x.factorization 3 = k+1 := valuation_three k
  have hpow : 3^(k+1) ∣ x := (three_prime.pow_dvd_iff_le_factorization hx).mpr hv.ge
  have hc : 3^(k+1) ∣ content x := by
    apply Finset.dvd_gcd
    intro p hp
    obtain ⟨hpp, hpx, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases he : p = 3
    · subst p
      obtain ⟨t, ht⟩ := hk
      have heq : coeff x 3 = x * t := by
        simp only [coeff, hv, ht, ← mul_assoc, Nat.div_mul_cancel hpx]
      rw [heq]
      exact dvd_mul_of_dvd_left hpow _
    · have hcop := ((Nat.coprime_primes three_prime hpp).mpr (Ne.symm he)).pow_left (k+1)
      have hd : 3^(k+1) ∣ x/p := hcop.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel hpx])
      exact dvd_mul_of_dvd_left hd _
  have hd := (balanced_iff (3^k) (by positivity) (w 2)).mp ⟨w, rfl, hb⟩
  have hci : ((3:ℤ)^(k+1)) ∣ (content x : ℤ) := by exact_mod_cast hc
  have hall := hci.trans hd
  simp only [slope, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hall
  rw [pow_succ, mul_assoc] at hall
  have h3 : (3:ℤ) ∣ 2^(3^k-1) * w 2 :=
    (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k ≠ 0)).mp hall
  have hcop : IsCoprime (3:ℤ) (2^(3^k-1)) := (show IsCoprime (3:ℤ) 2 by norm_num).pow_right
  exact hcop.dvd_of_dvd_mul_left h3

theorem progression_cost_lower {k : ℕ} (hk : 3 ∣ k+1) (w : ℕ → ℤ)
    (hw : Admissible (3^k) w) : 3 * 3^k ≤ inputCost (3^k) w := by
  obtain ⟨hb, hn⟩ := (admissible_iff (3^k) (by positivity) w).mp hw
  have hd := Int.natAbs_dvd_natAbs.mpr (three_dvd_weight hk w hb)
  have hle : 3 ≤ (w 2).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  simpa [cost_eq _ (by positivity : 0 < (3:ℕ)^k) w, Nat.mul_comm] using
    Nat.mul_le_mul_left (3^k) hle

end FormalDerivative.OnePlusPowerCost
