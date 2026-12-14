import FormalDerivativeCollatz.ConeTransfer

/-! On a doubling interval the weighted block masses control the
ordinary reciprocal series. Apply this after the ordered transfer. -/

namespace FormalDerivativeCollatz

open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def prefixMass (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, f k

noncomputable def reciprocalMass (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, f k / ((k:ℝ)+1)

variable {f : ℕ → ℝ} {a b : ℕ}

theorem prefixMass_mono (hf : ∀ k, 0 ≤ f k) : Monotone (prefixMass f) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => hf k)

theorem reciprocal_block (hf : ∀ k, 0 ≤ f k) (ha : 0 < a) (j : ℕ) :
    reciprocalMass f (2^(j+1)*a) - reciprocalMass f (2^j*a) ≤
      coneMass (prefixMass f) a (2*a) j := by
  have hab := Nat.mul_le_mul_left (2^j) (show a ≤ 2*a by omega)
  rw [pow_succ,mul_assoc,coneMass,reciprocalMass,reciprocalMass,prefixMass,prefixMass,
    ← sum_Ico_eq_sub _ hab,← sum_Ico_eq_sub _ hab,sum_div]
  apply sum_le_sum
  intro i hi
  have hh := (Nat.le_mul_of_pos_right (2^j) ha).trans (mem_Ico.mp hi).1
  exact div_le_div_of_nonneg_left (hf _) (by positivity)
    (by exact_mod_cast hh.trans (Nat.le_succ _))

theorem ThinCone.reciprocal (hf : ∀ k, 0 ≤ f k) (ha : 0 < a)
    (h : ThinCone (prefixMass f) a (2*a)) :
    Summable fun k : ℕ => f k / ((k:ℝ)+1) := by
  unfold ThinCone at h
  apply summable_of_sum_range_le (c := reciprocalMass f a +
    ∑' j, coneMass (prefixMass f) a (2*a) j) (fun k => div_nonneg (hf k) (by positivity))
  intro n
  have h₁ := sum_le_sum (s := range n) (fun j _ => reciprocal_block hf ha j)
  rw [sum_range_sub (fun j => reciprocalMass f (2^j*a)),pow_zero,one_mul] at h₁
  have h₂ := h.sum_le_tsum (range n)
    (fun j _ => coneMass_nonneg (prefixMass_mono hf) (show a ≤ 2*a by omega) j)
  have h₃ : n ≤ 2^n*a := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ ha)
  apply le_trans (b := reciprocalMass f (2^n*a))
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h₃)
      (fun k _ _ => div_nonneg (hf k) (by positivity))
  · linarith

theorem ThinCone.thin_jumps (ha : 0 < a) (hab : a < b)
    (h : ThinCone isolatedCount a b) : ThinJumps MissesOne := by
  have hj := ThinCone.pair_interval ha hab (h.variation hab.le) (Nat.lt_succ_self a)
    (show a+1 ≤ 2*(a+1) by omega)
  exact ThinCone.reciprocal (f := fun k => |pairJump MissesOne k|) (fun _ => abs_nonneg _)
    (Nat.succ_pos a) hj

theorem ThinJumps.adjacent (h : ThinJumps MissesOne) :
    Summable fun k : ℕ => adjacentChange k / ((k:ℝ)+1) := by
  have hs := missesOne_invariant.split_series h 1
  apply ThinCone.reciprocal (f := adjacentChange) (fun _ => abs_nonneg _)
    (show 0 < 1 by decide)
  apply Summable.of_nonneg_of_le (coneMass_nonneg variation_mono (by decide : 1 ≤ 2*1)) _ hs
  intro j
  rw [coneMass,← missesOne_invariant.variation_exact,show 2^j*(2*1) = 2*(2^j*1) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_self _ (sum_nonneg fun _ _ => abs_nonneg _)

theorem missesOne_density_of_local_isolated (ha : 0 < a) (hab : a < b)
    (h : ThinCone isolatedCount a b) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      Tendsto (fun n : ℕ => bitTotal MissesOne n / n) atTop (𝓝 c) :=
  missesOne_density_zero_one (h.thin_jumps ha hab)

theorem isolated_series_partial (N r : ℕ) :
    (∑ j ∈ range r, isolatedCount (2^j*N) / (2:ℝ)^j) +
      2*(isolatedCount (2^r*N) / (2:ℝ)^r) ≤ 2*N*isolatedHarmonic (2^r*N) := by
  induction r with
  | zero =>
    have h := isolated_block_cost (Nat.zero_le N)
    simp [isolatedCount,isolatedHarmonic] at h ⊢
    linarith
  | succ r ih =>
    have h := isolated_block_cost (Nat.mul_le_mul_right N
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r)))
    push_cast at h
    have hh : (isolatedCount (2^(r+1)*N) - isolatedCount (2^r*N)) / (2:ℝ)^r ≤
        2*N * (isolatedHarmonic (2^(r+1)*N) - isolatedHarmonic (2^r*N)) := by
      rw [div_le_iff₀ (by positivity)]
      apply h.trans_eq
      rw [pow_succ (2:ℝ)]
      ring
    rw [sum_range_succ,pow_succ (2:ℝ)]
    rw [sub_div] at hh
    linarith [show 2*(isolatedCount (2^(r+1)*N) / ((2:ℝ)^r*2)) =
      isolatedCount (2^(r+1)*N) / (2:ℝ)^r by ring]

theorem ThinIsolatedMisses.cone (hab : a ≤ b) (h : ThinIsolatedMisses) :
    ThinCone isolatedCount a b := by
  unfold ThinIsolatedMisses at h
  have hp (n : ℕ) : 0 ≤ isolatedCount n := sum_nonneg (fun _ _ => isolatedBit_nonneg _)
  have hs : Summable fun j : ℕ => isolatedCount (2^j*b) / (2:ℝ)^j := by
    apply summable_of_sum_range_le
      (c := 2*b*(∑' k : ℕ, orbitBit IsolatedMiss k / ((k:ℝ)+1)))
      (fun j => div_nonneg (hp _) (by positivity))
    intro r
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (h.sum_le_tsum (range (2^r*b)) (fun k _ =>
        div_nonneg (isolatedBit_nonneg k) (by positivity))) (by positivity : 0 ≤ 2*(b:ℝ)))
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg (hp _) (by positivity)))).trans
      (isolated_series_partial b r)
  exact Summable.of_nonneg_of_le (coneMass_nonneg isolatedCount_mono hab)
    (fun j => div_le_div_of_nonneg_right (sub_le_self _ (hp _)) (by positivity)) hs

theorem local_isolated_iff_global (ha : 0 < a) (hab : a < b) :
    ThinCone isolatedCount a b ↔ ThinIsolatedMisses :=
  ⟨fun h => thinIsolatedMisses_iff_adjacent.mpr (h.thin_jumps ha hab).adjacent,
    fun h => h.cone hab.le⟩

theorem local_isolated_iff_pair_jumps (ha : 0 < a) (hab : a < b) :
    ThinCone isolatedCount a b ↔ ThinJumps MissesOne :=
  ⟨fun h => h.thin_jumps ha hab,fun h => (local_isolated_iff_global ha hab).mpr
    (thinIsolatedMisses_iff_adjacent.mpr h.adjacent)⟩

end FormalDerivativeCollatz
