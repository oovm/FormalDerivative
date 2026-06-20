import FormalDerivativeRiemann.KummerFrobExactGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 Kummer 范数的最大列权重上界（逻辑块 S69）

S66 的粗上界是 `deg Norm(u)≤deg_Y u·d+m·b`。本块利用 Sylvester 矩阵的
下标结构证明更精确的版本：

`deg Norm(u) ≤ max_{j<m}(j·d+m·deg A_j)`。

证明要点：若一个置换项非零，令 `r_g=i-j`、`r_f=i-k` 为所用系数的
Y-下标。行置换给出 `Σr_g+Σr_f=m·n`；而 `f=Y^m-D` 的系数满足
`m·deg f_{r_f}+r_f·d≤m·d`。于是 `D` 的贡献与 `Σr_g·d` 正好抵消，
得到 `m·deg(product)≤Σ_g w_{r_g}≤m·max w_j`。

该上界是后续“唯一最高权重项精确次数”的基础；本块不断言精确等式。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- `Y^m-D` 的系数次数加权估计：`m·deg f_r+r·d≤m·d`（`r≤m`）。 -/
theorem m_mul_natDegree_kummerPolyY_coeff_add_le {m d r : ℕ} (hm : 0 < m)
    {D : F[X]} (hD : D.natDegree ≤ d) (hr : r ≤ m) :
    m * ((kummerPolyY m D).coeff r).natDegree + r * d ≤ m * d := by
  classical
  by_cases hr0 : r = 0
  · subst r
    have hcoeff : (kummerPolyY m D).coeff 0 = -D := by
      rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg (by omega), Polynomial.coeff_C]
      simp
    rw [hcoeff, Polynomial.natDegree_neg]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left m hD
  · by_cases hrm : r = m
    · subst r
      have hcoeff : (kummerPolyY m D).coeff m = 1 := by
        rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          if_pos rfl, Polynomial.coeff_C]
        simp [hm.ne']
      simp only [hcoeff, Polynomial.natDegree_one, Nat.mul_zero, zero_add]
      exact le_rfl
    · have hcoeff : (kummerPolyY m D).coeff r = 0 := by
        rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          if_neg hrm, Polynomial.coeff_C, if_neg hr0]
        simp
      rw [hcoeff]
      simp only [Polynomial.natDegree_zero, Nat.mul_zero, Nat.zero_mul, zero_add]
      exact Nat.mul_le_mul_right d hr

/-- 非零 `g` 矩阵项给出 `i=j+r`、`r≤n`，且矩阵项等于 `g_r`。 -/
theorem sylvester_g_entry_eq {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n : ℕ)
    (i : Fin (m + n)) (j : Fin m)
    (h : (sylvester f g m n) i (Fin.castAdd n j) ≠ 0) :
    j.val ≤ i.val ∧ i.val ≤ j.val + n ∧
      (sylvester f g m n) i (Fin.castAdd n j) = g.coeff (i.val - j.val) := by
  rw [sylvester] at h ⊢
  simp only [Matrix.of_apply, Fin.addCases_left] at h ⊢
  have hmem : i.val ∈ Set.Icc j.val (j.val + n) := by
    by_contra hnmem
    rw [if_neg hnmem] at h
    exact h rfl
  rw [if_pos hmem] at h ⊢
  exact ⟨hmem.1, hmem.2, rfl⟩

/-- 非零 `f` 矩阵项给出 `i=k+r`、`r≤m`，且矩阵项等于 `f_r`。 -/
theorem sylvester_f_entry_eq {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n : ℕ)
    (i : Fin (m + n)) (k : Fin n)
    (h : (sylvester f g m n) i (Fin.natAdd m k) ≠ 0) :
    k.val ≤ i.val ∧ i.val ≤ k.val + m ∧
      (sylvester f g m n) i (Fin.natAdd m k) = f.coeff (i.val - k.val) := by
  rw [sylvester] at h ⊢
  simp only [Matrix.of_apply, Fin.addCases_right] at h ⊢
  have hmem : i.val ∈ Set.Icc k.val (k.val + m) := by
    by_contra hnmem
    rw [if_neg hnmem] at h
    exact h rfl
  rw [if_pos hmem] at h ⊢
  exact ⟨hmem.1, hmem.2, rfl⟩

/-- **范数次数不超过各列最大权重**。 -/
theorem natDegree_normM_cfuncM_le_max_weight
    {m d : ℕ} (hm : 0 < m) {D : F[X]} (hD : D.natDegree ≤ d)
    (u : CFuncM m D) :
    (normM m D (cfuncMPoly u)).natDegree
      ≤ (Finset.univ : Finset (Fin m)).sup
          (fun j => kummerWeight d m j.val (u.A j)) := by
  classical
  let g : Polynomial (F[X]) := cfuncMPoly u
  let n : ℕ := g.natDegree
  let f : Polynomial (F[X]) := kummerPolyY m D
  let W : ℕ := (Finset.univ : Finset (Fin m)).sup
    (fun j => kummerWeight d m j.val (u.A j))
  have hW : ∀ j : Fin m, kummerWeight d m j.val (u.A j) ≤ W := by
    intro j
    exact Finset.le_sup (f := fun k : Fin m => kummerWeight d m k.val (u.A k))
      (Finset.mem_univ j)
  have hglast : g.natDegree < m := natDegree_cfuncMPoly_lt hm u
  have hgcoeff : ∀ r : ℕ, g.coeff r ≠ 0 → r < m := by
    intro r hr
    by_contra hrm
    exact hr (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le hglast (Nat.le_of_not_gt hrm)))
  let M := sylvester f g m n
  have hσdeg : ∀ σ : Equiv.Perm (Fin (m + n)),
      (∏ i : Fin (m + n), M (σ i) i).natDegree ≤ W := by
    intro σ
    let rg : Fin m → ℕ := fun j => (σ (Fin.castAdd n j)).val - j.val
    let rf : Fin n → ℕ := fun k => (σ (Fin.natAdd m k)).val - k.val
    let P : F[X] := ∏ i : Fin (m + n), M (σ i) i
    change P.natDegree ≤ W
    by_cases hP : P = 0
    · rw [hP, Polynomial.natDegree_zero]
      exact Nat.zero_le W
    have hE : ∀ i : Fin (m + n), M (σ i) i ≠ 0 := by
      intro i
      exact (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
    have hg : ∀ j : Fin m,
        j.val ≤ (σ (Fin.castAdd n j)).val ∧
        (σ (Fin.castAdd n j)).val ≤ j.val + n ∧
        M (σ (Fin.castAdd n j)) (Fin.castAdd n j) = g.coeff (rg j) := by
      intro j
      exact sylvester_g_entry_eq f g m n _ j (hE _)
    have hf : ∀ k : Fin n,
        k.val ≤ (σ (Fin.natAdd m k)).val ∧
        (σ (Fin.natAdd m k)).val ≤ k.val + m ∧
        M (σ (Fin.natAdd m k)) (Fin.natAdd m k) = f.coeff (rf k) := by
      intro k
      exact sylvester_f_entry_eq f g m n _ k (hE _)
    have hrg_lt : ∀ j : Fin m, rg j < m := by
      intro j
      have hne : g.coeff (rg j) ≠ 0 := by
        rw [← (hg j).2.2]
        exact hE _
      exact hgcoeff (rg j) hne
    have hf_le : ∀ k : Fin n, rf k ≤ m := fun k => by
      have h := (hf k).2.1
      dsimp only [rf]
      omega
    have hg_weight : ∀ j : Fin m,
        m * (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
          + rg j * d ≤ W := by
      intro j
      rw [(hg j).2.2]
      let jg : Fin m := ⟨rg j, hrg_lt j⟩
      have hcoeff : g.coeff (rg j) = u.A jg := by
        exact coeff_cfuncMPoly u jg
      rw [hcoeff]
      have hw := hW jg
      unfold kummerWeight at hw
      dsimp only [jg] at hw
      simpa only [Nat.mul_comm, Nat.add_comm] using hw
    have hf_weight : ∀ k : Fin n,
        m * (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
          + rf k * d ≤ m * d := by
      intro k
      rw [(hf k).2.2]
      exact m_mul_natDegree_kummerPolyY_coeff_add_le hm hD (hf_le k)
    have hidx : ∑ j : Fin m, rg j + ∑ k : Fin n, rf k = m * n := by
      have hperm : ∑ i : Fin (m + n), (σ i).val
          = ∑ i : Fin (m + n), i.val := Equiv.sum_comp σ (fun i => i.val)
      have hrowg : ∀ j : Fin m, (σ (Fin.castAdd n j)).val = j.val + rg j := by
        intro j
        dsimp only [rg]
        exact (Nat.add_sub_of_le (hg j).1).symm
      have hrowf : ∀ k : Fin n, (σ (Fin.natAdd m k)).val = k.val + rf k := by
        intro k
        dsimp only [rf]
        exact (Nat.add_sub_of_le (hf k).1).symm
      have hL : ∑ i : Fin (m + n), (σ i).val
          = (∑ j : Fin m, j.val + ∑ j : Fin m, rg j)
            + (∑ k : Fin n, k.val + ∑ k : Fin n, rf k) := by
        rw [Fin.sum_univ_add]
        congr 1
        · rw [show (∑ j : Fin m, (σ (Fin.castAdd n j)).val)
              = ∑ j : Fin m, (j.val + rg j) from Finset.sum_congr rfl (fun j _ => hrowg j),
            Finset.sum_add_distrib]
        · calc
            ∑ k : Fin n, (σ (Fin.natAdd m k)).val
                = ∑ k : Fin n, (k.val + rf k) :=
              Finset.sum_congr rfl (fun k _ => hrowf k)
            _ = ∑ k : Fin n, k.val + ∑ k : Fin n, rf k := Finset.sum_add_distrib
      have hRg : ∑ j : Fin m, (Fin.castAdd n j).val = ∑ j : Fin m, j.val :=
        Finset.sum_congr rfl (fun j _ => by simp)
      have hRf : ∑ k : Fin n, (Fin.natAdd m k).val
          = m * n + ∑ k : Fin n, k.val := by
        calc
          ∑ k : Fin n, (Fin.natAdd m k).val = ∑ k : Fin n, (m + k.val) :=
            Finset.sum_congr rfl (fun k _ => by simp)
          _ = ∑ k : Fin n, m + ∑ k : Fin n, k.val := Finset.sum_add_distrib
          _ = m * n + ∑ k : Fin n, k.val := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            simp [Nat.mul_comm]
      have hR : ∑ i : Fin (m + n), i.val
          = (∑ j : Fin m, j.val) + (m * n + ∑ k : Fin n, k.val) := by
        rw [Fin.sum_univ_add, hRg, hRf]
      rw [hL, hR] at hperm
      omega
    have hdegprod : P.natDegree
        = ∑ i : Fin (m + n), (M (σ i) i).natDegree := by
      exact Polynomial.natDegree_prod Finset.univ
        (fun i => M (σ i) i) (fun i _ => hE i)
    have hsum : m * ∑ i : Fin (m + n), (M (σ i) i).natDegree ≤ m * W := by
      rw [Fin.sum_univ_add, Nat.mul_add]
      simp only [Finset.mul_sum]
      have hgsum : m * ∑ j : Fin m,
          (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
          + (∑ j : Fin m, rg j) * d ≤ m * W := by
        have h := Finset.sum_le_sum (s := Finset.univ)
          (f := fun j : Fin m =>
            m * (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree + rg j * d)
          (fun j _ => hg_weight j)
        calc
          m * ∑ j : Fin m, (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
              + (∑ j : Fin m, rg j) * d
              = ∑ j : Fin m, m * (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
                  + ∑ j : Fin m, rg j * d := by
            rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ j : Fin m, (m * (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
                  + rg j * d) := Finset.sum_add_distrib.symm
          _ ≤ ∑ _j : Fin m, W := h
          _ = m * W := by simp
      have hfsum : m * ∑ k : Fin n,
          (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
          + (∑ k : Fin n, rf k) * d ≤ n * (m * d) := by
        have h := Finset.sum_le_sum (s := Finset.univ)
          (f := fun k : Fin n =>
            m * (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree + rf k * d)
          (fun k _ => hf_weight k)
        calc
          m * ∑ k : Fin n, (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
              + (∑ k : Fin n, rf k) * d
              = ∑ k : Fin n, m * (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
                  + ∑ k : Fin n, rf k * d := by
            rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ k : Fin n, (m * (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
                  + rf k * d) := Finset.sum_add_distrib.symm
          _ ≤ ∑ _k : Fin n, m * d := h
          _ = n * (m * d) := by simp
      have hcombo : m * ∑ j : Fin m,
          (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
          + m * ∑ k : Fin n, (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
          + ((∑ j : Fin m, rg j) * d + (∑ k : Fin n, rf k) * d)
          ≤ m * W + n * (m * d) := by
        have h := add_le_add hgsum hfsum
        omega
      have hrg : (∑ j : Fin m, rg j) * d + (∑ k : Fin n, rf k) * d
          = (m * n) * d := by
        rw [← add_mul, hidx]
      have hnm : n * (m * d) = (m * n) * d := by ring
      have hcombo' : m * ∑ j : Fin m,
          (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
          + m * ∑ k : Fin n, (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
          + (m * n) * d ≤ m * W + (m * n) * d := by
        calc
          _ = m * ∑ j : Fin m,
              (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
              + m * ∑ k : Fin n, (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
              + ((∑ j : Fin m, rg j) * d + (∑ k : Fin n, rf k) * d) := by rw [hrg]
          _ ≤ m * W + n * (m * d) := hcombo
          _ = m * W + (m * n) * d := by rw [hnm]
      have hcombo'' : m * ∑ j : Fin m,
          (M (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
          + m * ∑ k : Fin n, (M (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree
          ≤ m * W := by
        exact Nat.le_of_add_le_add_right hcombo'
      simpa only [Finset.mul_sum] using hcombo''
    have hmul : m * P.natDegree ≤ m * W := by
      rw [hdegprod]
      exact hsum
    exact Nat.le_of_mul_le_mul_left hmul hm
  change (resultant f g m n).natDegree ≤ W
  rw [resultant, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro σ _
  calc
    ((↑↑(Equiv.Perm.sign σ) : F[X]) * ∏ i, M (σ i) i).natDegree
        ≤ (∏ i, M (σ i) i : F[X]).natDegree := by
      calc
        ((↑↑(Equiv.Perm.sign σ) : F[X]) * ∏ i, M (σ i) i).natDegree
            ≤ (↑↑(Equiv.Perm.sign σ) : F[X]).natDegree
                + (∏ i, M (σ i) i : F[X]).natDegree := Polynomial.natDegree_mul_le
        _ = (∏ i, M (σ i) i : F[X]).natDegree := by simp
    _ ≤ W := hσdeg σ

/-- 用统一权重 `≤t` 表述的最大权重界。 -/
theorem natDegree_normM_cfuncM_le_of_all_weight {m d t : ℕ} (hm : 0 < m)
    {D : F[X]} (hD : D.natDegree ≤ d) {u : CFuncM m D}
    (hu : ∀ j : Fin m, kummerWeight d m j.val (u.A j) ≤ t) :
    (normM m D (cfuncMPoly u)).natDegree ≤ t := by
  exact (natDegree_normM_cfuncM_le_max_weight hm hD u).trans
    (Finset.sup_le (fun j _ => hu j))

end Kummer
end FormalDerivativeRiemann
