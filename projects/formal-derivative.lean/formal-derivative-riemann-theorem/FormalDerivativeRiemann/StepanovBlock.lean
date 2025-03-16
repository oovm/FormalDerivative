import FormalDerivativeRiemann.StepanovGeneral
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 块空间：`Σ_i X^{q i} u_i(X)` 的维数与次数

对 `0 ≤ i ≤ N`、`0 ≤ j ≤ b`（`b < q`），取单项式 `X^{q i + j}`。本文件定义
它们张成的块空间 `blockSpace q N b`，并证明：

* `blockMon_injective`：`(i,j) ↦ q i + j` 在块指标上单射；
* `blockMon_linearIndependent`：块单项式线性无关；
* `finrank_blockSpace`：`finrank = (N+1)(b+1)`；
* `blockSpace_natDegree_le`：块空间中多项式的次数 `≤ q N + b`。

这些是 Stepanov 辅助多项式 `r = f^m(gU+V)` 的维数对消与次数预算输入。
-/

namespace FormalDerivativeRiemann

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 块指标 `(i,j)`，`0 ≤ i ≤ N`，`0 ≤ j ≤ b`。 -/
abbrev BlockIdx (N b : ℕ) := Σ _ : Fin (N + 1), Fin (b + 1)

/-- 块单项式 `X^{q i + j}`。 -/
noncomputable abbrev blockMon (q : ℕ) {N b : ℕ} (p : BlockIdx N b) : F[X] :=
  Polynomial.monomial (q * p.1.val + p.2.val) 1

/-- Stepanov 块空间：由块单项式张成。 -/
noncomputable def blockSpace (q N b : ℕ) : Submodule F F[X] :=
  Submodule.span F (Set.range (blockMon (F := F) q (N := N) (b := b)))

theorem blockMon_injective {q N b : ℕ} (hq : b < q) :
    Function.Injective (blockMon (F := F) q (N := N) (b := b)) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  have hexp : q * i1.val + j1.val = q * i2.val + j2.val := by
    have h' := (Polynomial.monomial_eq_monomial_iff.mp h)
    rcases h' with ⟨he, -⟩ | ⟨hzero, -⟩
    · exact he
    · exact absurd hzero one_ne_zero
  have hqpos : 0 < q := by
    have : 0 < b + 1 := Nat.succ_pos b
    omega
  have hjlt1 : j1.val < q := by
    have : j1.val < b + 1 := j1.isLt
    omega
  have hjlt2 : j2.val < q := by
    have : j2.val < b + 1 := j2.isLt
    omega
  have hmod : j1.val % q = j2.val % q := by
    have := congrArg (fun n : ℕ => n % q) hexp
    simpa [Nat.mul_add_mod_self_left] using this
  have hj : j1.val = j2.val := by
    rwa [Nat.mod_eq_of_lt hjlt1, Nat.mod_eq_of_lt hjlt2] at hmod
  have hi : i1.val = i2.val := by
    apply Nat.mul_left_cancel hqpos
    have h' : q * i1.val + j1.val = q * i2.val + j1.val := by
      simpa [hj] using hexp
    exact Nat.add_right_cancel h'
  have hi' : i1 = i2 := Fin.ext hi
  have hj' : j1 = j2 := Fin.ext hj
  rw [hi', hj']

theorem blockMon_linearIndependent {q N b : ℕ} (hq : b < q) :
    LinearIndependent F (blockMon (F := F) q (N := N) (b := b)) := by
  have hinj : Function.Injective (blockMon (F := F) q (N := N) (b := b)) :=
    blockMon_injective (F := F) (N := N) (b := b) hq
  have hmono : LinearIndependent F
      (fun k : ℕ => (Polynomial.monomial k (1 : F) : F[X])) := by
    simpa using (Polynomial.basisMonomials F).linearIndependent
  have hcomp : LinearIndependent F
      (fun p : BlockIdx N b =>
        (Polynomial.monomial (q * p.1.val + p.2.val) (1 : F) : F[X])) :=
    hmono.comp (fun p : BlockIdx N b => q * p.1.val + p.2.val) (by
      intro p1 p2 he
      exact hinj (by
        simpa [blockMon] using congrArg (fun n => Polynomial.monomial n (1 : F)) he))
  exact hcomp

/-- 块空间维数：`(N+1)(b+1)`。 -/
theorem finrank_blockSpace {q N b : ℕ} (hq : b < q) :
    Module.finrank F (blockSpace (F := F) q N b) = (N + 1) * (b + 1) := by
  unfold blockSpace
  rw [finrank_span_eq_card (blockMon_linearIndependent (F := F) hq)]
  simp [BlockIdx, Fintype.card_sigma, Finset.card_univ]

/-- 块空间中多项式的次数不超过 `q N + b`。 -/
theorem blockSpace_natDegree_le {q N b : ℕ} {p : F[X]}
    (hp : p ∈ blockSpace (F := F) q N b) : p.natDegree ≤ q * N + b := by
  unfold blockSpace at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      have hi : i.val ≤ N := by
        have := i.isLt
        omega
      have hj : j.val ≤ b := by
        have := j.isLt
        omega
      rw [blockMon, Polynomial.natDegree_monomial_eq _ one_ne_zero]
      exact Nat.add_le_add (Nat.mul_le_mul_left q hi) hj
  | zero => simp
  | add x y _ _ ihx ihy =>
      exact (Polynomial.natDegree_add_le x y).trans (max_le ihx ihy)
  | smul a x _ ih =>
      exact (Polynomial.natDegree_smul_le a x).trans ih

/-- 在商 `F[X]/(X^q − X)` 中，`X^{q i} ≡ X^i`（`i < q`）。 -/
theorem X_pow_mul_mod {q i : ℕ} (hq : 1 < q) (hi : i < q) :
    (X ^ (q * i) : F[X]) %ₘ (X ^ q - X) = X ^ i := by
  have hdegX : (X : F[X]).degree < (q : WithBot ℕ) := by
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hmonic : (X ^ q - X : F[X]).Monic :=
    Polynomial.monic_X_pow_sub (p := (X : F[X])) hdegX
  have hdvd : (X ^ q - X : F[X]) ∣ X ^ (q * i) - X ^ i := by
    have h := (Commute.all (X ^ q : F[X]) X).sub_dvd_pow_sub_pow i
    rwa [← pow_mul] at h
  rw [Polynomial.modByMonic_eq_of_dvd_sub hmonic hdvd]
  rw [Polynomial.modByMonic_eq_self_iff hmonic, Polynomial.degree_X_pow_sub_X hq,
    Polynomial.degree_X_pow]
  exact_mod_cast hi

/-- 块单项式在商 `X^q − X` 中化为普通单项式 `X^{i+j}`。 -/
theorem blockMon_mod {q N b : ℕ} (hq : 1 < q) (hNb : N + b < q)
    (p : BlockIdx N b) :
    (blockMon (F := F) q p) %ₘ (X ^ q - X) = X ^ (p.1.val + p.2.val) := by
  have hdegX : (X : F[X]).degree < (q : WithBot ℕ) := by
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hmonic : (X ^ q - X : F[X]).Monic :=
    Polynomial.monic_X_pow_sub (p := (X : F[X])) hdegX
  have hij : p.1.val + p.2.val < q := by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  have hbase : (X ^ q - X : F[X]) ∣ (X ^ q) ^ p.1.val - X ^ p.1.val :=
    (Commute.all (X ^ q : F[X]) X).sub_dvd_pow_sub_pow p.1.val
  have hfac : blockMon (F := F) q p - X ^ (p.1.val + p.2.val)
      = ((X ^ q) ^ p.1.val - X ^ p.1.val) * X ^ p.2.val := by
    calc
      blockMon (F := F) q p - X ^ (p.1.val + p.2.val)
          = X ^ (q * p.1.val + p.2.val) - X ^ (p.1.val + p.2.val) := by
            rw [blockMon, ← Polynomial.X_pow_eq_monomial]
      _ = X ^ (q * p.1.val) * X ^ p.2.val - X ^ p.1.val * X ^ p.2.val := by
            rw [← pow_add, ← pow_add]
      _ = (X ^ q) ^ p.1.val * X ^ p.2.val - X ^ p.1.val * X ^ p.2.val := by
            rw [← pow_mul]
      _ = ((X ^ q) ^ p.1.val - X ^ p.1.val) * X ^ p.2.val := by ring
  have hdvd : (X ^ q - X : F[X]) ∣
      blockMon (F := F) q p - X ^ (p.1.val + p.2.val) := by
    rw [hfac]
    exact dvd_mul_of_dvd_left hbase _
  rw [Polynomial.modByMonic_eq_of_dvd_sub hmonic hdvd]
  rw [Polynomial.modByMonic_eq_self_iff hmonic, Polynomial.degree_X_pow_sub_X hq,
    Polynomial.degree_X_pow]
  exact_mod_cast hij

/-- 模首一多项式的余数对加法线性。 -/
theorem modByMonic_add_eq {M p q : F[X]} (hM : M.Monic) :
    (p + q) %ₘ M = p %ₘ M + q %ₘ M := by
  have hdiff : M ∣ (p + q) - (p %ₘ M + q %ₘ M) := by
    have h1 : M ∣ p - p %ₘ M := by
      have h := dvd_modByMonic_sub p M
      simpa [neg_sub] using dvd_neg.mpr h
    have h2 : M ∣ q - q %ₘ M := by
      have h := dvd_modByMonic_sub q M
      simpa [neg_sub] using dvd_neg.mpr h
    convert dvd_add h1 h2 using 1
    ring
  rw [Polynomial.modByMonic_eq_of_dvd_sub hM hdiff]
  rw [Polynomial.modByMonic_eq_self_iff hM]
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt (Polynomial.degree_modByMonic_lt p hM) (Polynomial.degree_modByMonic_lt q hM))

/-- 模首一多项式的余数对纯量乘法线性。 -/
theorem modByMonic_smul_eq {M : F[X]} (hM : M.Monic) (a : F) (p : F[X]) :
    (a • p) %ₘ M = a • (p %ₘ M) := by
  have h1 : M ∣ p - p %ₘ M := by
    have h := dvd_modByMonic_sub p M
    simpa [neg_sub] using dvd_neg.mpr h
  have hdiff : M ∣ a • p - a • (p %ₘ M) := by
    rw [← smul_sub, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right h1 (C a)
  rw [Polynomial.modByMonic_eq_of_dvd_sub hM hdiff]
  rw [Polynomial.modByMonic_eq_self_iff hM]
  exact lt_of_le_of_lt (Polynomial.degree_smul_le a (p %ₘ M))
    (Polynomial.degree_modByMonic_lt p hM)

/-- 块空间中多项式的模 `X^q − X` 余数次数不超过 `N + b`。 -/
theorem blockSpace_mod_natDegree_le {q N b : ℕ} (hq : 1 < q) (hNb : N + b < q)
    {p : F[X]} (hp : p ∈ blockSpace (F := F) q N b) :
    (p %ₘ (X ^ q - X)).natDegree ≤ N + b := by
  have hdegX : (X : F[X]).degree < (q : WithBot ℕ) := by
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hmonic : (X ^ q - X : F[X]).Monic :=
    Polynomial.monic_X_pow_sub (p := (X : F[X])) hdegX
  unfold blockSpace at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      rw [blockMon_mod (F := F) hq hNb]
      rw [Polynomial.natDegree_X_pow]
      have hi : i.val ≤ N := by
        have := i.isLt
        omega
      have hj : j.val ≤ b := by
        have := j.isLt
        omega
      omega
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [modByMonic_add_eq (F := F) hmonic]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ihx ihy)
  | smul a x _ ih =>
      rw [modByMonic_smul_eq (F := F) hmonic]
      exact (Polynomial.natDegree_smul_le a _).trans ih

end FormalDerivativeRiemann
