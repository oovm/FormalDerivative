import FormalDerivativeSchanuel.AxN2Forms
import FormalDerivativeSchanuel.AxRowRelation
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Rat.Defs

/-!
# 整数行张成 `ℚⁿ`：检测行消去常系数关系的最后一环

[AxRowRelation.exists_row_detecting_and_annihilating](./AxRowRelation.lean) 已经证明：
对每个非零整数向量 `a`，同一模型给出一行 `r(a)`，满足

* `a · r(a) = [E : F] ≠ 0`（检测），
* 对每条常系数微分关系 `c`，有 `c · r(a) = 0`（消去）。

本文件把这两条性质合成真正的「无非常系数关系」：

1. `rat_exists_int_mul`：任意有理向量都可乘以非零整数成为整数向量；
2. `row_span_top`：检测性质推出所有行在 `ℚ` 上张成 `ℚⁿ`。
   否则存在非零有理正交向量，清分母得到非零整数向量 `a`，
   而检测行满足 `a · r(a) ≠ 0`，与正交矛盾；
3. `dotLinear`：把整数行与常系数 `c` 的点积读成 `K` 中的值；
4. `constant_relation_free`：行张成 `ℚⁿ` 时，与所有行正交的常系数向量必为零。

这一步不涉及任何新的分析输入，只是检测与消去两条性质的线性代数收口。
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxRowSpan

open FormalDerivative

/-! ## 有理向量的整数化 -/

/-- 任意有理向量乘以非零自然数后成为整数向量。 -/
theorem rat_exists_int_mul {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ∃ (N : ℕ) (a : ι → ℤ), N ≠ 0 ∧ ∀ i, (a i : ℚ) = (N : ℚ) * v i := by
  classical
  refine ⟨∏ j, (v j).den, fun i =>
    (v i).num * ((∏ j ∈ Finset.univ.erase i, (v j).den : ℕ) : ℤ), ?_, fun i => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => (v j).den_ne_zero
  · have hN : (∏ j : ι, (v j).den) =
        (v i).den * ∏ j ∈ Finset.univ.erase i, (v j).den := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)]
    have hscalar : ((v i).num : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) =
        ((v i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) * v i := by
      calc ((v i).num : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ))
          = (((v i).num : ℚ) / ((v i).den : ℚ)) * ((v i).den : ℚ) *
              (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) := by
            field_simp
        _ = v i * ((v i).den : ℚ) *
              (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) := by
            rw [Rat.num_div_den]
        _ = ((v i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) * v i := by
            ring
    rw [hN]
    push_cast
    exact hscalar

/-! ## 对偶向量与点积 -/

/-- 有限维对偶中的线性泛函按标准基展开成点积。 -/
theorem dual_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℚ}
    (q : Module.Dual ℚ (ι → ℚ)) :
    q v = ∑ i, v i * q (Pi.single i 1) := by
  classical
  have hv : v = ∑ i : ι, v i • (Pi.single i (1 : ℚ) : ι → ℚ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **行张成**：若每个非零整数向量都被它对应的行检测，则所有行在 `ℚ` 上张成 `ℚⁿ`。 -/
theorem row_span_top {ι : Type*} [Fintype ι]
    (row : {a : ι → ℤ // a ≠ 0} → (ι → ℤ))
    (hdet : ∀ a, ∑ i, a.1 i * row a i ≠ 0) :
    Submodule.span ℚ (Set.range fun a : {a : ι → ℤ // a ≠ 0} =>
      (fun i => (row a i : ℚ))) = ⊤ := by
  classical
  set R : {a : ι → ℤ // a ≠ 0} → (ι → ℚ) := fun a i => (row a i : ℚ) with hR
  set W := Submodule.span ℚ (Set.range R) with hWdef
  by_contra hne
  have hdual : W.dualAnnihilator ≠ ⊥ := by
    intro hbot
    apply hne
    have hinj := (Subspace.dualAnnihilator_inj (K := ℚ) (V := ι → ℚ)
      (W := W) (W' := ⊤)).mp ?_
    · simpa using hinj
    · rw [hbot, Submodule.dualAnnihilator_top]
  obtain ⟨q, hqmem, hqne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual
  set v : ι → ℚ := fun i => q (Pi.single i 1) with hvdef
  have hvne : v ≠ 0 := by
    intro hv
    apply hqne
    apply LinearMap.ext
    intro u
    rw [dual_apply_eq_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hvi : q (Pi.single i 1) = 0 := by
      simpa [hvdef] using congrFun hv i
    rw [hvi, mul_zero]
  have hqrow : ∀ a : {a : ι → ℤ // a ≠ 0}, ∑ i, R a i * v i = 0 := by
    intro a
    have hmem : R a ∈ W := Submodule.subset_span ⟨a, rfl⟩
    have hq0 : q (R a) = 0 :=
      (Submodule.mem_dualAnnihilator (W := W) q).mp hqmem (R a) hmem
    rw [dual_apply_eq_sum] at hq0
    simpa [hvdef, mul_comm] using hq0
  obtain ⟨N, aint, hN, hNa⟩ := rat_exists_int_mul v
  have hane : aint ≠ 0 := by
    intro ha
    apply hvne
    funext i
    have hi : (aint i : ℚ) = 0 := by rw [ha]; simp
    have h0 : (N : ℚ) * v i = 0 := by rw [← hNa i, hi]
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hN)
  have horth : ∑ i, aint i * row ⟨aint, hane⟩ i = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hscaled : ∑ i, R ⟨aint, hane⟩ i * ((N : ℚ) * v i) = 0 := by
      have h1 : (∑ i, R ⟨aint, hane⟩ i * ((N : ℚ) * v i)) =
          (N : ℚ) * ∑ i, R ⟨aint, hane⟩ i * v i := by
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hqrow ⟨aint, hane⟩, mul_zero]
    have h2 : ∑ i, (aint i : ℚ) * (row ⟨aint, hane⟩ i : ℚ) = 0 := by
      rw [← hscaled]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hNa i]
      ring
    simpa using h2
  exact hdet ⟨aint, hane⟩ horth

/-! ## 常系数关系的排除 -/

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

/-- 把行与常系数向量的点积读成 `K` 中的值。 -/
noncomputable def dotLinear {ι : Type*} [Fintype ι] (c : ι → Ck) :
    (ι → ℚ) →ₗ[ℚ] K where
  toFun u := ∑ i, algebraMap ℚ K (u i) * (c i : K)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' q u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def,
      Finset.mul_sum, mul_assoc]

/-- 一条整数行与常系数向量的点积为零。 -/
theorem dotLinear_row {ι : Type*} [Fintype ι] (c : ι → Ck) (row : ι → ℤ)
    (hrow : ∑ i, c i * (row i : Ck) = 0) :
    dotLinear D hD c (fun i => (row i : ℚ)) = 0 := by
  classical
  have hcast : ∀ i, algebraMap ℚ K ((row i : ℚ)) = (row i : K) := by
    intro i; exact map_intCast (algebraMap ℚ K) (row i)
  have hterm : ∀ i, algebraMap ℚ K ((row i : ℚ)) * (c i : K) =
      algebraMap Ck K (c i * (row i : Ck)) := by
    intro i
    rw [hcast, map_mul]
    rw [show (row i : K) = algebraMap Ck K (row i : Ck) from rfl]
    rw [show (c i : K) = algebraMap Ck K (c i) from rfl]
    ring
  simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, hrow, map_zero]

/-- **常系数关系为零**：若所有整数行张成 `ℚⁿ`，且每个常系数向量与所有行正交，
则这个常系数向量必为零。 -/
theorem constant_relation_free {ι : Type*} [Fintype ι]
    (c : ι → Ck) (row : {a : ι → ℤ // a ≠ 0} → (ι → ℤ))
    (hdet : ∀ a, ∑ i, a.1 i * row a i ≠ 0)
    (hann : ∀ a, ∑ i, c i * (row a i : Ck) = 0) :
    ∀ i, c i = 0 := by
  classical
  set R : {a : ι → ℤ // a ≠ 0} → (ι → ℚ) := fun a i => (row a i : ℚ) with hR
  have htop : Submodule.span ℚ (Set.range R) = ⊤ := row_span_top row hdet
  intro j
  have hj : (Pi.single j (1 : ℚ) : ι → ℚ) ∈ Submodule.span ℚ (Set.range R) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, f, g, hg⟩ := (Submodule.mem_span_set').mp hj
  have hmap : (dotLinear D hD c) (∑ t, f t • (g t : ι → ℚ)) =
      ∑ t, f t • (dotLinear D hD c) (g t) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ =>
      (map_smul (dotLinear D hD c) (f t) ((g t : ι → ℚ)))
  rw [hg] at hmap
  have hgzero : ∀ t, (dotLinear D hD c) (g t) = 0 := by
    intro t
    obtain ⟨a, ha⟩ := (g t).2
    rw [← ha, hR]
    exact dotLinear_row D hD c (row a) (hann a)
  have hzero : ∑ t, f t • (dotLinear D hD c) (g t) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    rw [hgzero t, smul_zero]
  rw [hzero] at hmap
  have hsingle : (dotLinear D hD c) (Pi.single j (1 : ℚ)) = (c j : K) := by
    simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hsingle] at hmap
  exact Subtype.val_injective hmap

end AxRowSpan

end FormalDerivativeSchanuel
