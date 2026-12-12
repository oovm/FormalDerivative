import FormalDerivativeRiemann.UnsignedMoebiusRow

/-!
# 平方窗口上过早取绝对值必然导致发散
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def cellMass (a : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)^(-a) - ((n : ℝ)+1)^(-a))/a

theorem cellMass_nonneg {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ cellMass a n := by
  rw [cellMass, ← grid_power_mass ha (by positivity : (0 : ℝ) < n)]
  apply setIntegral_nonneg measurableSet_Ico
  intro x hx
  exact Real.rpow_nonneg ((Nat.cast_nonneg n).trans hx.1) _

theorem cellMass_sum {a : ℝ} {m b : ℕ} (h : m ≤ b) :
    ∑ n ∈ Ico m b, cellMass a n = ((m : ℝ)^(-a) - (b : ℝ)^(-a))/a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb, ih, cellMass, Nat.cast_add, Nat.cast_one]
    ring

noncomputable def unsignedMuWindow (a : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc (N+1) (squareCutoff N), cellMass a n * unsignedMuRow N n

theorem muSquareWindow_le_unsigned {a : ℝ} (ha : 0 < a) (N : ℕ) :
    muSquareWindow a N ≤ unsignedMuWindow a N := by
  apply sum_le_sum
  intro n hn
  have ht := (mem_Icc.mp hn).1
  exact mul_le_mul_of_nonneg_left (muResidual_le_unsigned ht)
    (cellMass_nonneg ha (by omega))

theorem unsigned_block_lower {a C : ℝ} (ha : 0 < a) {m N : ℕ}
    (hm : N+1 ≤ m) (hh : 2*m ≤ (N+1)^2)
    (h : ∀ n ∈ Ico m (2*m), C * (m : ℝ)^a ≤ unsignedMuRow N n) :
    C * ((1 - (2 : ℝ)^(-a))/a) ≤ unsignedMuWindow a N := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (∑ n ∈ Ico m (2*m), cellMass a n * (C * (m : ℝ)^a)) =
      C * ((1 - (2 : ℝ)^(-a))/a) := by
    rw [← sum_mul, cellMass_sum (by omega : m ≤ 2*m), Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm0.le, Real.rpow_neg hm0.le]
    have hne := (Real.rpow_pos_of_pos hm0 a).ne'
    field_simp
  rw [← he]
  unfold unsignedMuWindow
  refine (sum_le_sum (s := Ico m (2*m)) (g := fun n => cellMass a n * unsignedMuRow N n)
    (fun n hn => mul_le_mul_of_nonneg_left (h n hn)
      (cellMass_nonneg ha (by have := (mem_Ico.mp hn).1; omega)))).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    rw [mem_Icc, squareCutoff]
    omega
  intro n hn _
  have ht := (mem_Icc.mp hn).1
  exact mul_nonneg (cellMass_nonneg ha (by omega)) (by unfold unsignedMuRow; positivity)

theorem unsignedMuWindow_diverges {a : ℝ} (ha : 1/2 ≤ a) (hu : a < 1) :
    Tendsto (unsignedMuWindow a) atTop atTop := by
  have ha0 : 0 < a := by linarith
  let c := (1-(2:ℝ)^(-a))/a
  have hc : 0 < c := div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ)<2) (by linarith))) ha0
  apply tendsto_atTop.2
  intro B
  let C := max B 0 / c
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hc.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp (unsignedMuRow_large ha hu hC)
  filter_upwards [eventually_ge_atTop (M+2)] with N hN
  let m := (N+1)^2 / 2
  have hl : N+1 ≤ m := by
    unfold m
    have : 2*(N+1) ≤ (N+1)^2 := by nlinarith
    omega
  have hh : 2*m ≤ (N+1)^2 := by unfold m; omega
  refine (show B ≤ C*c from (le_max_left _ _).trans_eq (div_mul_cancel₀ _ hc.ne').symm).trans
    (unsigned_block_lower ha0 hl hh ?_)
  intro n hn
  have hmn := (mem_Ico.mp hn).1
  have hd : (N+1)^2 ≤ 4*n := by unfold m at hmn; omega
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ))
    (by exact_mod_cast hmn) ha0.le) hC).trans (hM n (by omega) N hd)

end FormalDerivativeRiemann.ClassicalZeta
