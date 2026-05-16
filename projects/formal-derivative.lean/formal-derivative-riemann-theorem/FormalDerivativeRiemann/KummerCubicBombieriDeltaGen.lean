import FormalDerivativeRiemann.KummerCubicBombieriFrobGen
import FormalDerivativeRiemann.KummerCubicBombieriToolkit
import FormalDerivativeRiemann.KummerCubicBombieriDelta

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 `δ` 编码与辅助函数：任意次数（逻辑块 S22）

* `poleOrder_add_le_gen`：`poleOrder (u+v) ≤ max (poleOrder u) (poleOrder v)`
  （任意 `d`、`3 ∤ d`；机械推广 S8b-3c 的 12 个交叉项控制）；
* `poleOrder_sum_le_of_forall_le_gen`：有限和的极点阶上界；
* `deltaGen`/`WofGen`：任意次数的扭幂编码与 Bombieri 辅助函数；
* `poleOrder_delta_le_gen`：`≤ p^j·n + (m + 2d)`；
* `poleOrder_Wof_le_gen`：`≤ n + p^E·(m + 2d)`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}
/-- **极点阶的加法上界**：`poleOrder(u+v) ≤ max (poleOrder u) (poleOrder v)`。 -/
theorem poleOrder_add_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (u v : CFunc3 D) :
    poleOrder (add u v) ≤ max (poleOrder u) (poleOrder v) := by
  set M := max (poleOrder u) (poleOrder v) with hM
  have huA : 3 * u.A.natDegree ≤ M :=
    (three_mul_natDegree_le_poleOrder_gen hD hd u).trans (le_max_left _ _)
  have hvA : 3 * v.A.natDegree ≤ M :=
    (three_mul_natDegree_le_poleOrder_gen hD hd v).trans (le_max_right _ _)
  have huB : u.B = 0 ∨ d + 3 * u.B.natDegree ≤ M := by
    by_cases h : u.B = 0
    · exact Or.inl h
    · exact Or.inr ((d_add_three_mul_natDegree_le_poleOrder_gen hD hd h).trans
        (le_max_left _ _))
  have hvB : v.B = 0 ∨ d + 3 * v.B.natDegree ≤ M := by
    by_cases h : v.B = 0
    · exact Or.inl h
    · exact Or.inr ((d_add_three_mul_natDegree_le_poleOrder_gen hD hd h).trans
        (le_max_right _ _))
  have huC : u.C = 0 ∨ 2 * d + 3 * u.C.natDegree ≤ M := by
    by_cases h : u.C = 0
    · exact Or.inl h
    · exact Or.inr ((two_d_add_three_mul_natDegree_le_poleOrder_gen hD hd h).trans
        (le_max_left _ _))
  have hvC : v.C = 0 ∨ 2 * d + 3 * v.C.natDegree ≤ M := by
    by_cases h : v.C = 0
    · exact Or.inl h
    · exact Or.inr ((two_d_add_three_mul_natDegree_le_poleOrder_gen hD hd h).trans
        (le_max_right _ _))
  have ht1 : (3 * u.A ^ 2 * v.A).natDegree ≤ M := by
    have hdeg : (3 * u.A ^ 2 * v.A).natDegree ≤ 2 * u.A.natDegree + v.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) (u.A ^ 2) v.A
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (u.A ^ 2).natDegree ≤ 2 * u.A.natDegree := Polynomial.natDegree_pow_le
      omega
    rcases le_total u.A.natDegree v.A.natDegree with h | h <;> omega
  have ht2 : (3 * u.A * v.A ^ 2).natDegree ≤ M := by
    have hdeg : (3 * u.A * v.A ^ 2).natDegree ≤ u.A.natDegree + 2 * v.A.natDegree := by
      have h := natDegree_mul_three_le (3 : F[X]) u.A (v.A ^ 2)
      have h3 : ((3 : F[X])).natDegree = 0 := by simp
      have h2 : (v.A ^ 2).natDegree ≤ 2 * v.A.natDegree := Polynomial.natDegree_pow_le
      omega
    rcases le_total u.A.natDegree v.A.natDegree with h | h <;> omega
  have ht3 : (3 * D * u.B ^ 2 * v.B).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvB with hB' | hB'
      · simp [hB']
      · have hdeg : (3 * D * u.B ^ 2 * v.B).natDegree
            ≤ d + 2 * u.B.natDegree + v.B.natDegree := by
          have h := natDegree_mul_three_le (3 * D : F[X]) (u.B ^ 2) v.B
          have hD3 := natDegree_three_mul_D_le_gen hD
          have h2 : (u.B ^ 2).natDegree ≤ 2 * u.B.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht4 : (3 * D * v.B ^ 2 * u.B).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvB with hB' | hB'
      · simp [hB']
      · have hdeg : (3 * D * v.B ^ 2 * u.B).natDegree
            ≤ d + 2 * v.B.natDegree + u.B.natDegree := by
          have h := natDegree_mul_three_le (3 * D : F[X]) (v.B ^ 2) u.B
          have hD3 := natDegree_three_mul_D_le_gen hD
          have h2 : (v.B ^ 2).natDegree ≤ 2 * v.B.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht5 : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree ≤ M := by
    rcases huC with hC | hC
    · simp [hC]
    · rcases hvC with hC' | hC'
      · simp [hC']
      · have hdeg : (3 * D ^ 2 * u.C ^ 2 * v.C).natDegree
            ≤ 2 * d + 2 * u.C.natDegree + v.C.natDegree := by
          have h := natDegree_mul_three_le (3 * D ^ 2 : F[X]) (u.C ^ 2) v.C
          have hD3 := natDegree_three_mul_D_sq_le_gen hD
          have h2 : (u.C ^ 2).natDegree ≤ 2 * u.C.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have ht6 : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree ≤ M := by
    rcases huC with hC | hC
    · simp [hC]
    · rcases hvC with hC' | hC'
      · simp [hC']
      · have hdeg : (3 * D ^ 2 * v.C ^ 2 * u.C).natDegree
            ≤ 2 * d + 2 * v.C.natDegree + u.C.natDegree := by
          have h := natDegree_mul_three_le (3 * D ^ 2 : F[X]) (v.C ^ 2) u.C
          have hD3 := natDegree_three_mul_D_sq_le_gen hD
          have h2 : (v.C ^ 2).natDegree ≤ 2 * v.C.natDegree :=
            Polynomial.natDegree_pow_le
          omega
        omega
  have hs1 : (3 * D * u.A * v.B * v.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * v.B * v.C).natDegree
            ≤ d + u.A.natDegree + v.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B v.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hs2 : (3 * D * v.A * u.B * v.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * u.B * v.C).natDegree
            ≤ d + v.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B v.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hs3 : (3 * D * v.A * v.B * u.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * v.B * u.C).natDegree
            ≤ d + v.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A v.B u.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hs4 : (3 * D * u.A * u.B * v.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases hvC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * u.B * v.C).natDegree
            ≤ d + u.A.natDegree + u.B.natDegree + v.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A u.B v.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hs5 : (3 * D * u.A * v.B * u.C).natDegree ≤ M := by
    rcases hvB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * u.A * v.B * u.C).natDegree
            ≤ d + u.A.natDegree + v.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) u.A v.B u.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hs6 : (3 * D * v.A * u.B * u.C).natDegree ≤ M := by
    rcases huB with hB | hB
    · simp [hB]
    · rcases huC with hC | hC
      · simp [hC]
      · have hdeg : (3 * D * v.A * u.B * u.C).natDegree
            ≤ d + v.A.natDegree + u.B.natDegree + u.C.natDegree := by
          have h := natDegree_mul_four_le (3 * D : F[X]) v.A u.B u.C
          have hD3 := natDegree_three_mul_D_le_gen hD
          omega
        omega
  have hpos : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C).natDegree ≤ M := by
    have h5 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
        + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
        + 3 * D ^ 2 * u.C ^ 2 * v.C).natDegree ≤ M := by
      have h4 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
          + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B).natDegree ≤ M := by
        have h3 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
            + 3 * D * u.B ^ 2 * v.B).natDegree ≤ M := by
          have h2 : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2).natDegree ≤ M :=
            (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 ht3)
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 ht4)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h4 ht5)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h5 ht6)
  have hneg : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
      + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
      + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C).natDegree ≤ M := by
    have h5 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
        + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
        + 3 * D * u.A * v.B * u.C).natDegree ≤ M := by
      have h4 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C).natDegree ≤ M := by
        have h3 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
            + 3 * D * v.A * v.B * u.C).natDegree ≤ M := by
          have h2 : (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C).natDegree ≤ M :=
            (Polynomial.natDegree_add_le _ _).trans (max_le hs1 hs2)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 hs3)
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 hs4)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h4 hs5)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h5 hs6)
  have hR : (3 * u.A ^ 2 * v.A + 3 * u.A * v.A ^ 2
      + 3 * D * u.B ^ 2 * v.B + 3 * D * v.B ^ 2 * u.B
      + 3 * D ^ 2 * u.C ^ 2 * v.C + 3 * D ^ 2 * v.C ^ 2 * u.C
      - (3 * D * u.A * v.B * v.C + 3 * D * v.A * u.B * v.C
          + 3 * D * v.A * v.B * u.C + 3 * D * u.A * u.B * v.C
          + 3 * D * u.A * v.B * u.C + 3 * D * v.A * u.B * u.C)).natDegree ≤ M :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hpos hneg)
  rw [poleOrder, normPoly_add]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hR)
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (le_max_left _ _) (le_max_right _ _))

/-- **有限和的极点阶上界（任意 `d`）**。 -/
theorem poleOrder_sum_le_of_forall_le_gen {ι : Type*} {d : ℕ} (hD : D.natDegree = d)
    (hd : d % 3 ≠ 0) (s : Finset ι) (u : ι → CFunc3 D) {M : ℕ}
    (h : ∀ i ∈ s, poleOrder (u i) ≤ M) :
    poleOrder (∑ i ∈ s, u i) ≤ M := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact (poleOrder_zero (D := D)).trans_le (Nat.zero_le _)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (poleOrder_add_le_gen hD hd _ _).trans (max_le ?_ ?_)
      · exact h a (Finset.mem_insert_self a s)
      · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- 扭幂编码 `δ(b) = Σ_i b_i^{p^j} · s_i`（任意 `d`）。 -/
noncomputable def deltaGen (p : ℕ) [Fact p.Prime] [CharP F p] (d j n m : ℕ)
    (b : Fin m → Param3Gen F d n) : CFunc3 D :=
  ∑ i : Fin m, mul (powFrob p j ((b i).toCFunc D)) (smono3Gen d i)

/-- 辅助函数 `W = Σ_i c_i · s_i^{p^E}`（任意 `d`）。 -/
noncomputable def WofGen (p : ℕ) [Fact p.Prime] [CharP F p] (d E m : ℕ)
    (c : Fin m → CFunc3 D) : CFunc3 D :=
  ∑ i : Fin m, mul (c i) (powFrob p E (smono3Gen d i))

/-- **`δ` 的极点阶上界（任意 `d`）**：`poleOrder(δ(b)) ≤ p^j·n + (m + 2d)`。 -/
theorem poleOrder_delta_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p] {j n m : ℕ} (he1 : 0 < p ^ j)
    (h3 : 3 ∣ p ^ j - 1) (hn : 2 * d ≤ n)
    (b : Fin m → Param3Gen F d n) :
    poleOrder (deltaGen (D := D) p d j n m b) ≤ p ^ j * n + (m + 2 * d) := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  refine poleOrder_sum_le_of_forall_le_gen hD hd Finset.univ _
    (M := p ^ j * n + (m + 2 * d)) ?_
  intro i _
  refine (poleOrder_mul_le _ _).trans ?_
  have h1 : poleOrder (powFrob p j ((b i).toCFunc D)) ≤ p ^ j * n :=
    (poleOrder_powFrob_le_gen (D := D) p hD hd he1 h3 _).trans
      (Nat.mul_le_mul_left _ (Param3Gen.poleOrder_toCFunc_le hD hd hn (b i)))
  have h2 : poleOrder (smono3Gen (D := D) d (i : ℕ)) ≤ m + 2 * d := by
    rw [poleOrder_smono3Gen hD hD0 hd]
    have hi : (i : ℕ) < m := i.isLt
    have := smonoWeightGen_le hd (d := d) (i := (i : ℕ))
    omega
  omega

/-- **`W` 的极点阶上界（任意 `d`）**：`poleOrder(Wof c) ≤ n + p^E·(m + 2d)`。 -/
theorem poleOrder_Wof_le_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p] {E m n : ℕ}
    (h3E : 3 ∣ p ^ E - 1) {c : Fin m → CFunc3 D}
    (hc : ∀ i, poleOrder (c i) ≤ n) :
    poleOrder (WofGen (D := D) p d E m c) ≤ n + p ^ E * (m + 2 * d) := by
  have hd0 : d ≠ 0 := by
    intro h0
    exact hd (by rw [h0])
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hD
    exact hd0 hD.symm
  refine poleOrder_sum_le_of_forall_le_gen hD hd Finset.univ _
    (M := n + p ^ E * (m + 2 * d)) ?_
  intro i _
  refine (poleOrder_mul_le _ _).trans ?_
  have h1 : poleOrder (powFrob p E (smono3Gen (D := D) d (i : ℕ)))
      ≤ p ^ E * (m + 2 * d) := by
    refine (poleOrder_powFrob_le_gen (D := D) p hD hd
      (pow_pos (Fact.out : p.Prime).pos E) h3E _).trans ?_
    rw [poleOrder_smono3Gen hD hD0 hd]
    exact Nat.mul_le_mul_left _ (by
      have hi : (i : ℕ) < m := i.isLt
      have := smonoWeightGen_le hd (d := d) (i := (i : ℕ))
      omega)
  have h2 := hc i
  omega

end CFunc3

end FormalDerivativeRiemann

