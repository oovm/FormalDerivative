import FormalDerivativeRiemann.DedekindFrobFundamentalBand
import FormalDerivativeElementary.LiftedMeshLength
import FormalDerivativeElementary.ExponentialMeshBuffer

/-! Real-coordinate cells underlying the common prime section. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000


def realLiftCells (N : ℕ) (L r : ℝ) (c : ℕ → ℝ) (f : ℕ → ℤ) : Set ℝ :=
  {x | ∃ i < N, x ∈ Set.Icc (Real.exp (c i + r + f i * L))
    (Real.exp (c (i+1) - r + f i * L))}

theorem realLiftCells.mem_iff {N : ℕ} {L r x : ℝ} {c : ℕ → ℝ} {f : ℕ → ℤ}
    (hx : 0 < x) :
    x ∈ realLiftCells N L r c f ↔ Real.log x ∈ bufferedLogCells N L r c f := by
  simp only [realLiftCells,bufferedLogCells,Set.mem_ofPred_eq,Set.mem_Icc,
    Real.le_log_iff_exp_le hx,Real.log_le_iff_le_exp hx]

variable {P : Finset ℕ} {N q n B : ℕ} {ε : ℝ} {c : ℕ → ℝ} {f : ℕ → ℤ}

theorem realLiftCells.bounds (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (hB : B = q^n) (hf : ∀ i, f i ∈ liftPeriods n) {i : ℕ} (hi : i < N) :
    -Real.log B ≤ c i + f i * Real.log q ∧
      c (i+1) + f i * Real.log q ≤ Real.log B := by
  have hL := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have h0 := hc.cut_le hL (Nat.zero_le i) hi.le
  have h1 := hc.cut_le hL (show i+1 ≤ N from hi) le_rfl
  rw [hc.1] at h0
  rw [hc.2.1] at h1
  obtain ⟨ha,hb⟩ := mem_Ico.mp (hf i)
  have ha' : -(n:ℝ) ≤ f i := by exact_mod_cast ha
  have hb' : (f i:ℝ)+1 ≤ n := by exact_mod_cast (show f i+1 ≤ (n:ℤ) by omega)
  rw [hB,Nat.cast_pow,Real.log_pow]
  exact ⟨by linarith only [h0,mul_le_mul_of_nonneg_right ha' hL.le],
    by linarith only [h1,mul_le_mul_of_nonneg_right hb' hL.le]⟩

theorem realLiftCells.range (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (hB : B = q^n) (hf : ∀ i, f i ∈ liftPeriods n) :
    realLiftCells N (Real.log q) 0 c f ⊆ Set.Icc (1/(B:ℝ)) B := by
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr (hB.symm ▸ pow_pos (by omega : 0 < q) n)
  rintro x ⟨i,hi,hl,hr⟩
  rw [add_zero] at hl
  rw [sub_zero] at hr
  obtain ⟨ha,hb⟩ := realLiftCells.bounds hc hq hB hf hi
  have H := (Real.exp_le_exp.mpr ha).trans hl
  rw [Real.exp_neg,Real.exp_log hp,← one_div] at H
  exact ⟨H,hr.trans ((Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log hp))⟩

theorem realLiftCells.buffer (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (hB : B = q^n) (hf : ∀ i, f i ∈ liftPeriods n) (he : 0 < ε)
    {δ : ℝ} (hd : δ * B < ε) {x y : ℝ}
    (hx : x ∈ realLiftCells N (Real.log q) ε c f) (hy : |y-x| ≤ δ) :
    y ∈ interior (realLiftCells N (Real.log q) 0 c f) := by
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr (hB.symm ▸ pow_pos (by omega : 0 < q) n)
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨ha,_⟩ := realLiftCells.bounds hc hq hB hf hi
  rw [add_right_comm (c i) ε,sub_add_eq_add_sub] at hx
  have h := exp_cell_buffer hp ha he hd hx hy
  apply mem_interior.mpr
  refine ⟨_,?_,isOpen_Ioo,h⟩
  intro z hz
  exact ⟨i,hi,by simpa only [add_zero,sub_zero] using Set.Ioo_subset_Icc_self hz⟩

theorem realLiftCells.covers (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (f : ℕ → ℤ) {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, x * (q:ℝ)^k ∈ realLiftCells N (Real.log q) 0 c f := by
  obtain ⟨k,⟨i,hi,hl,hr⟩,_⟩ := lifted_multiplicative_section hc hq f hx
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨k,(realLiftCells.mem_iff (mul_pos hx (zpow_pos hq' k))).mpr ⟨i,hi,?_⟩⟩
  simpa only [add_zero,sub_zero,Set.mem_Icc] using And.intro hl hr.le

end FormalDerivativeRiemann.Dedekind
