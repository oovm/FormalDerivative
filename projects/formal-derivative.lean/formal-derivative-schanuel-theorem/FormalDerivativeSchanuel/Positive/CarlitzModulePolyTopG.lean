import FormalDerivativeSchanuel.Positive.CarlitzModuleTopG

/-!
# 一般素数幂 `q = p^f`：`C_A(u)` 的顶项与 `w`-侧支撑（25 号 · 「验收按所有 q」）

* 求值展开 `C_A(x) = Σ_{n∈supp A} a_n·C_{θ^n}(x)`；
* `A ≠ 0`、`d = deg A` 时 `C_A(u)` 的顶项为 `u^{q^d}`（顶项系数为 `A` 的首项系数，非零）；
* `w = 1/(θ+1)` 侧：归纳证明 `(θ+1)^{q^n}·C_{θ^n}(w)` 的支撑 ≤ 0，
  并推广到 `(θ+1)^{q^{deg B}}·C_B(w)`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Polynomial HahnSeries

variable {F : Type*} [Field F] [Fintype F]

/-! ## 求值展开与有限和 -/

/-- **求值展开**：`C_A(x) = Σ_{n∈supp A} a_n·C_{θ^n}(x)`。 -/
theorem eval_carlitzPolyG (A : Polynomial F) (x : LaurentSeries F) :
    (carlitzPolyG F A).eval x
      = A.sum (fun n a => algebraMap F (LaurentSeries F) a
          * (carlitzThetaIterG F n).eval x) := by
  classical
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [carlitzPolyG_add, Polynomial.eval_add, hA, hB]
      exact (Polynomial.sum_add_index A B
        (fun n a => algebraMap F (LaurentSeries F) a * (carlitzThetaIterG F n).eval x)
        (fun n => by simp) (fun n a b => by simp [map_add, add_mul])).symm
  | monomial n a =>
      rw [carlitzPolyG_monomial]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      simp [Polynomial.eval_mul]

/-- **有限和的支撑上界**。 -/
theorem hasSupportLeG_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries F)
    (M : ℤ) (h : ∀ i ∈ s, HasSupportLeG (f i) M) :
    HasSupportLeG (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSupportLeG_zero (F := F) M
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl

/-! ## `C_A(u)` 的顶项 -/

/-- **`C_A(u)` 的顶项**：`u^{q^{deg A}}`（`A ≠ 0`）。 -/
theorem hasTopG_eval_carlitzPolyG (A : Polynomial F) (hA : A ≠ 0) :
    HasTopG ((carlitzPolyG F A).eval (uG F))
      (((Fintype.card F ^ A.natDegree : ℕ) : ℤ)) := by
  classical
  set d : ℕ := A.natDegree with hd
  rw [eval_carlitzPolyG, Polynomial.sum_def]
  have hterm : ∀ n ∈ A.support,
      algebraMap F (LaurentSeries F) (A.coeff n) * (carlitzThetaIterG F n).eval (uG F)
        = algebraMap F (LaurentSeries F) (A.coeff n) * iterEvalG (F := F) n := by
    intro n _
    rfl
  rw [Finset.sum_congr rfl hterm]
  have hdmem : d ∈ A.support := by
    rw [Polynomial.mem_support_iff, hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hA
  have hsplit : (∑ n ∈ A.support,
        algebraMap F (LaurentSeries F) (A.coeff n) * iterEvalG (F := F) n)
      = algebraMap F (LaurentSeries F) (A.coeff d) * iterEvalG (F := F) d
        + ∑ n ∈ A.support.erase d,
            algebraMap F (LaurentSeries F) (A.coeff n) * iterEvalG (F := F) n := by
    rw [← Finset.sum_erase_add _ _ hdmem]
    ring
  rw [hsplit]
  have htop : HasTopG (algebraMap F (LaurentSeries F) (A.coeff d) * iterEvalG (F := F) d)
      (((Fintype.card F ^ d : ℕ) : ℤ)) :=
    (hasTopG_iterEvalG d).const_mul (Polynomial.mem_support_iff.mp hdmem)
  have hrest : HasSupportLeG
      (∑ n ∈ A.support.erase d,
        algebraMap F (LaurentSeries F) (A.coeff n) * iterEvalG (F := F) n)
      (((Fintype.card F ^ d : ℕ) : ℤ) - 1) := by
    apply hasSupportLeG_finset_sum
    intro n hn
    rw [Finset.mem_erase] at hn
    obtain ⟨hnd, hnsupp⟩ := hn
    have hnle : n ≤ d := Polynomial.le_natDegree_of_mem_supp n hnsupp
    have hnlt : n < d := lt_of_le_of_ne hnle hnd
    have hq1 : 1 < Fintype.card F := by
      have := two_le_card F
      omega
    have hpow_lt : Fintype.card F ^ n < Fintype.card F ^ d :=
      Nat.pow_lt_pow_right hq1 hnlt
    have hle : (((Fintype.card F ^ n : ℕ) : ℤ))
        ≤ (((Fintype.card F ^ d : ℕ) : ℤ)) - 1 := by
      have h2 : ((Fintype.card F ^ n : ℕ) : ℤ)
          < ((Fintype.card F ^ d : ℕ) : ℤ) := by exact_mod_cast hpow_lt
      linarith
    exact ((hasTopG_iterEvalG n).const_mul
      (Polynomial.mem_support_iff.mp hnsupp)).1.mono hle
  have hlt : (((Fintype.card F ^ d : ℕ) : ℤ) - 1) < (((Fintype.card F ^ d : ℕ) : ℤ)) := by
    have hpos : (1 : ℤ) ≤ ((Fintype.card F ^ d : ℕ) : ℤ) := by
      have : 0 < Fintype.card F ^ d := pow_pos Fintype.card_pos d
      exact_mod_cast this
    omega
  exact htop.add hrest hlt

/-! ## `w = 1/(θ+1)` 侧 -/

/-- `w = 1/(θ+1)`。 -/
noncomputable def wG : LaurentSeries F := (thetaG F + 1)⁻¹

/-- `θ+1 ≠ 0`。 -/
theorem one_add_thetaG_ne_zero : (thetaG F + 1 : LaurentSeries F) ≠ 0 := by
  intro h
  have hT : HasTopG (thetaG F + 1) 0 := by
    have := (hasTopG_one (F := F)).add (hasTopG_thetaG (F := F)).1
      (by norm_num : (-1 : ℤ) < 0)
    simpa [add_comm] using this
  rw [h] at hT
  exact hT.2 (by simp)

/-- **`θ+1` 的顶项**：`u^0`。 -/
theorem hasTopG_one_add_thetaG : HasTopG (thetaG F + 1) 0 := by
  have := (hasTopG_one (F := F)).add (hasTopG_thetaG (F := F)).1
    (by norm_num : (-1 : ℤ) < 0)
  simpa [add_comm] using this

/-- `(θ+1)^m` 的支撑上界为 `0`。 -/
theorem hasSupportLeG_one_add_thetaG_pow (m : ℕ) :
    HasSupportLeG ((thetaG F + 1) ^ m) 0 := by
  simpa using ((hasTopG_one_add_thetaG (F := F)).pow m).1

/-- **归纳主体**：`(θ+1)^{q^n}·C_{θ^n}(w)` 的支撑不超过 `0`。 -/
theorem hasSupportLeG_shift_iterEvalAt_wG (n : ℕ) :
    HasSupportLeG ((thetaG F + 1) ^ (Fintype.card F ^ n)
      * (carlitzThetaIterG F n).eval (wG (F := F))) 0 := by
  induction n with
  | zero =>
      have h : (thetaG F + 1) ^ (Fintype.card F ^ 0)
          * (carlitzThetaIterG F 0).eval (wG (F := F)) = 1 := by
        rw [show Fintype.card F ^ 0 = 1 from pow_zero _, pow_one]
        simp only [carlitzThetaIterG_zero, Polynomial.eval_X, wG]
        exact mul_inv_cancel₀ one_add_thetaG_ne_zero
      rw [h]
      exact (hasTopG_one (F := F)).1
  | succ n ih =>
      have hqpos : 0 < Fintype.card F := Fintype.card_pos
      have hq : Fintype.card F = (Fintype.card F - 1) + 1 :=
        (Nat.sub_one_add_one hqpos.ne').symm
      have hpow_assoc : ∀ a : LaurentSeries F,
          a ^ Fintype.card F = a ^ (Fintype.card F - 1) * a := by
        intro a
        conv_lhs => rw [hq]
        rw [pow_succ]
      have hstep : (thetaG F + 1) ^ (Fintype.card F ^ (n + 1))
            * (carlitzThetaIterG F (n + 1)).eval (wG (F := F))
          = thetaG F * ((thetaG F + 1) ^ (Fintype.card F ^ n)) ^ (Fintype.card F - 1)
              * ((thetaG F + 1) ^ (Fintype.card F ^ n)
                * (carlitzThetaIterG F n).eval (wG (F := F)))
            + ((thetaG F + 1) ^ (Fintype.card F ^ n)
                * (carlitzThetaIterG F n).eval (wG (F := F))) ^ Fintype.card F := by
        rw [carlitzThetaIterG_succ, Polynomial.eval_comp, carlitzThetaPolyG_eval,
          show Fintype.card F ^ (n + 1) = Fintype.card F ^ n * Fintype.card F from
            pow_succ _ _, pow_mul, mul_pow, hpow_assoc]
        ring
      have hbase : HasTopG ((thetaG F + 1) ^ (Fintype.card F ^ n)) 0 := by
        simpa using (hasTopG_one_add_thetaG (F := F)).pow (Fintype.card F ^ n)
      have htheta : HasTopG
          (thetaG F * ((thetaG F + 1) ^ (Fintype.card F ^ n)) ^ (Fintype.card F - 1))
          (-1) := by
        have h1 : HasTopG (((thetaG F + 1) ^ (Fintype.card F ^ n)) ^ (Fintype.card F - 1)) 0 := by
          simpa using hbase.pow (Fintype.card F - 1)
        have := (hasTopG_thetaG (F := F)).mul h1
        simpa using this
      have hterm1 : HasSupportLeG
          (thetaG F * ((thetaG F + 1) ^ (Fintype.card F ^ n)) ^ (Fintype.card F - 1)
            * ((thetaG F + 1) ^ (Fintype.card F ^ n)
              * (carlitzThetaIterG F n).eval (wG (F := F)))) (-1) :=
        htheta.1.mul ih
      have hterm2 : HasSupportLeG
          (((thetaG F + 1) ^ (Fintype.card F ^ n)
            * (carlitzThetaIterG F n).eval (wG (F := F))) ^ Fintype.card F) 0 := by
        simpa using ih.pow (Fintype.card F)
      have hsum : HasSupportLeG
          (thetaG F * ((thetaG F + 1) ^ (Fintype.card F ^ n)) ^ (Fintype.card F - 1)
              * ((thetaG F + 1) ^ (Fintype.card F ^ n)
                * (carlitzThetaIterG F n).eval (wG (F := F)))
            + ((thetaG F + 1) ^ (Fintype.card F ^ n)
                * (carlitzThetaIterG F n).eval (wG (F := F))) ^ Fintype.card F) 0 := by
        have h := HasSupportLeG.add hterm2 hterm1 (by norm_num :
          (-1 : ℤ) ≤ 0)
        simpa [add_comm] using h
      rw [hstep]
      exact hsum

/-- **`(θ+1)^{q^{deg B}}·C_B(w)` 的支撑上界为 `0`**。 -/
theorem hasSupportLeG_shift_carlitzPolyG_wG (B : Polynomial F) :
    HasSupportLeG ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
      * (carlitzPolyG F B).eval (wG (F := F))) 0 := by
  classical
  rw [eval_carlitzPolyG, Polynomial.sum_def, Finset.mul_sum]
  apply hasSupportLeG_finset_sum
  intro n hn
  have hnle : n ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
  have h2n : Fintype.card F ^ n ≤ Fintype.card F ^ B.natDegree :=
    Nat.pow_le_pow_right Fintype.card_pos hnle
  have hfac : (thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
      = (thetaG F + 1) ^ (Fintype.card F ^ B.natDegree - Fintype.card F ^ n)
        * (thetaG F + 1) ^ (Fintype.card F ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel h2n]
  rw [show (thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
        * (algebraMap F (LaurentSeries F) (B.coeff n)
          * (carlitzThetaIterG F n).eval (wG (F := F)))
      = algebraMap F (LaurentSeries F) (B.coeff n)
        * ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree)
            * (carlitzThetaIterG F n).eval (wG (F := F))) from by ring]
  rw [hfac, mul_assoc]
  have hy : HasSupportLeG
      ((thetaG F + 1) ^ (Fintype.card F ^ B.natDegree - Fintype.card F ^ n)
        * ((thetaG F + 1) ^ (Fintype.card F ^ n)
          * (carlitzThetaIterG F n).eval (wG (F := F)))) 0 :=
    (hasSupportLeG_one_add_thetaG_pow _).mul (hasSupportLeG_shift_iterEvalAt_wG n)
  exact HasSupportLeG.const_mul hy (B.coeff n)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
