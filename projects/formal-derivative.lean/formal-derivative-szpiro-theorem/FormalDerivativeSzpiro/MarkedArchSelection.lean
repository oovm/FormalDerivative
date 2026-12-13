import FormalDerivativeSzpiro.MarkedOldDepthMass
import FormalDerivativeElementary.GeometricSumSeparation
import Mathlib.Data.Fintype.Pigeonhole

/-! At one infinite place at most one of a bounded coprime family
can be small. Choose one degree simultaneously for every embedding. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem arch_small_unique (v : InfinitePlace K) (x : K) {B : ℕ} (hb : 0 < B)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmB : m ≤ B) (hnB : n ≤ B)
    (hc : m.Coprime n) (ha : v (powerSum x m) < (2*(B:ℝ))⁻¹)
    (hd : v (powerSum x n) < (2*(B:ℝ))⁻¹) : False := by
  have ht : 1 ≤ (n:ℝ)*v (powerSum x m) + (m:ℝ)*v (powerSum x n) :=
    FormalDerivativeElementary.geom_coprime_separation v.val x m n hm hn hc
  have hb' : (0:ℝ) < B := by positivity
  have h1 := mul_lt_mul_of_pos_left ha hb'
  have h2 := mul_lt_mul_of_pos_left hd hb'
  have h3 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ B by exact_mod_cast hnB)
    (v.val.nonneg (powerSum x m))
  have h4 := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ B by exact_mod_cast hmB)
    (v.val.nonneg (powerSum x n))
  have he : (B:ℝ) * (2*(B:ℝ))⁻¹ = 1/2 := by field_simp
  rw [he] at h1 h2
  have hlt := add_lt_add (h3.trans_lt h1) (h4.trans_lt h2)
  exact ht.not_gt (hlt.trans_eq (by norm_num))

theorem common_arch_degree (x : K) (S : Finset ℕ) {B : ℕ} (hb : 0 < B)
    (hs : Fintype.card (InfinitePlace K) < S.card)
    (hr : ∀ n ∈ S, 0 < n ∧ n ≤ B)
    (hc : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → Nat.Coprime m n) :
    ∃ n ∈ S, ∀ v : InfinitePlace K, (2*(B:ℝ))⁻¹ ≤ v (powerSum x n) := by
  by_contra! h
  have hbad (i : ↥S) : ∃ v : InfinitePlace K, v (powerSum x i.val) < (2*(B:ℝ))⁻¹ :=
    h i.val i.property
  choose f hf using hbad
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hs)
  have hi := hf i
  rw [he] at hi
  exact arch_small_unique (f j) x hb (hr _ i.property).1 (hr _ j.property).1
    (hr _ i.property).2 (hr _ j.property).2
    (hc _ i.property _ j.property (fun e => hij (Subtype.ext e))) hi (hf j)

noncomputable def powerArchMass (x : K) (n : ℕ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (powerSum x n)⁻¹)

theorem powerArchMass_le {x : K} {n B : ℕ} (hb : 0 < B)
    (ha : ∀ v : InfinitePlace K, (2*(B:ℝ))⁻¹ ≤ v (powerSum x n)) :
    powerArchMass x n ≤ totalWeight K * Real.log (2*(B:ℝ)) := by
  have ht : 1 ≤ 2*(B:ℝ) := by
    have : (1:ℝ) ≤ B := by exact_mod_cast hb
    linarith
  rw [totalWeight_eq_sum_mult,Nat.cast_sum,Finset.sum_mul]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : 0 < v (powerSum x n) := lt_of_lt_of_le (by positivity) (ha v)
  rw [map_inv₀,Real.posLog]
  exact max_le (Real.log_nonneg ht)
    (Real.log_le_log (inv_pos.mpr he) ((inv_le_comm₀ he (by positivity)).mpr (ha v)))

end FormalDerivative.Szpiro.FieldProfile.Line
