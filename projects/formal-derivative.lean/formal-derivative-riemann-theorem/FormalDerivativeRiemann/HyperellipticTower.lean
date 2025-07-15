import FormalDerivativeRiemann.HyperellipticBombieri
import FormalDerivativeRiemann.BombieriTower

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 超椭圆曲线偶数层塔的一致 Bombieri 界（任意亏格）

`HyperellipticBombieri` 在 `#F = p^{2μ}` 的域上给出双侧仿射点数界
`|N_aff − #F| ≤ (3g+2)√#F`（`deg f = 2g+1`）。本文件把它接到常域塔的偶数层：

* `BQ_two_mul_le_of_bombieri_gen_pow`：`#k = p^m`、`p ≠ 2`、`deg f = 2g+1`、
  `2g+2 ≤ p^(m*s)` 时，`‖BQ (chiResC f) (2s)‖ ≤ (3g+2)(#k)^s`；
* `BQ_two_mul_le_of_bombieri_gen`：更弱的充分条件 `2g+2 ≤ #k`；
* `BQ_two_mul_le_of_bombieri_gen_eventual`：阈值为 `S` 的最终版本
  （`2g+2 ≤ p^(m*S)`、`S ≤ s`），供 `#k` 较小的高亏格曲线使用。

常数 `3g+2` 与塔层 `s` 无关——这正是“整塔一致幂和界”的输入，配合
L 多项式的次数/首项（Riemann–Roch 侧）即可得到尖锐根模长。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-! ## 偶数层 Bombieri 界（任意亏格） -/

section EvenLayerGen

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **偶数层的 Bombieri 界（任意亏格）**：`#k = p^m`、`p ≠ 2`、`deg f = 2g+1`、
`2g+2 ≤ p^(m*s)` 时，`‖BQ (chiResC f) (2s)‖ ≤ (3g+2)(#k)^s`。 -/
theorem BQ_two_mul_le_of_bombieri_gen_pow {f : k[X]} {d g : ℕ} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (s : ℕ) (hs : 1 ≤ s) (he : 2 * g + 2 ≤ p ^ (m * s)) :
    ‖BQ (chiResC f) (2 * s)‖ ≤ (3 * g + 2) * (Fintype.card k : ℝ) ^ s := by
  classical
  haveI : NeZero (2 * s) := ⟨by omega⟩
  haveI : Fintype (FiniteField.Extension k p (2 * s)) := Fintype.ofFinite _
  haveI : DecidableEq (FiniteField.Extension k p (2 * s)) := Classical.decEq _
  haveI : CharP (FiniteField.Extension k p (2 * s)) p :=
    (Algebra.charP_iff (ZMod p) (FiniteField.Extension k p (2 * s)) p).mp (ZMod.charP p)
  -- 层的大小与特征无关地读作 `q^{2s}`
  have hcardE : Fintype.card (FiniteField.Extension k p (2 * s))
      = Fintype.card k ^ (2 * s) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := k) (p := p) (n := 2 * s),
      ← Nat.card_eq_fintype_card]
  have hcardE' : Fintype.card (FiniteField.Extension k p (2 * s)) = p ^ (2 * (m * s)) := by
    rw [hcardE, hcardk, ← pow_mul]
    congr 1
    ring
  -- 把 `f` 搬到第 `2s` 层
  set f' : (FiniteField.Extension k p (2 * s))[X] :=
    f.map (algebraMap k (FiniteField.Extension k p (2 * s))) with hf'
  have hdegE : f'.natDegree = d := by
    rw [hf', Polynomial.natDegree_map, hdeg]
  have hb := CFunc.affCount_abs_le_sqrt_gen
    (F := FiniteField.Extension k p (2 * s)) (p := p) (μ := m * s) (f := f')
    (d := d) (g := g) hp2 hdegE hd hcardE' he
  -- Bombieri 的仿射点数即 `aeval` 计数
  have haff : affCount f'
      = (univ.filter (fun pt : FiniteField.Extension k p (2 * s) ×
          FiniteField.Extension k p (2 * s) => pt.2 ^ 2 = aeval pt.1 f)).card := by
    unfold affCount
    simp only [hf', Polynomial.eval_map_algebraMap]
  set N : ℕ := (univ.filter (fun pt : FiniteField.Extension k p (2 * s) ×
    FiniteField.Extension k p (2 * s) => pt.2 ^ 2 = aeval pt.1 f)).card with hNdef
  have hNaff := Naff_aeval_sub_card_eq_BQ (k := k)
    (K := FiniteField.Extension k p (2 * s)) (f := f) (j := 2 * s)
    (by omega) (by rw [ringChar.eq (R := k) p]; exact hp2) hcardE
  have hN' : (((N : ℤ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℤ) : ℤ) : ℂ)
      = BQ (chiResC f) (2 * s) := hNaff
  have hreal : |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)|
      ≤ (3 * g + 2) * Real.sqrt
          (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) := by
    rw [← haff]
    exact hb
  have hnormeq : ‖BQ (chiResC f) (2 * s)‖
      = |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)| := by
    rw [← hN']
    have hcast : (((N : ℤ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℤ) : ℤ) : ℂ)
        = (((N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt : Real.sqrt (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)
      = (Fintype.card k : ℝ) ^ s := by
    rw [hcardE, Nat.cast_pow, show 2 * s = s * 2 from by ring, pow_mul,
      Real.sqrt_sq (by positivity)]
  calc ‖BQ (chiResC f) (2 * s)‖
      = |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)| := hnormeq
    _ ≤ (3 * g + 2) * Real.sqrt
          (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) := hreal
    _ = (3 * g + 2) * (Fintype.card k : ℝ) ^ s := by rw [hsqrt]

/-- **偶数层的 Bombieri 界（任意亏格，弱条件）**：只需 `2g+2 ≤ #k`。 -/
theorem BQ_two_mul_le_of_bombieri_gen {f : k[X]} {d g : ℕ} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hq : 2 * g + 2 ≤ Fintype.card k) (s : ℕ) (hs : 1 ≤ s) :
    ‖BQ (chiResC f) (2 * s)‖ ≤ (3 * g + 2) * (Fintype.card k : ℝ) ^ s := by
  refine BQ_two_mul_le_of_bombieri_gen_pow hp2 hcardk hdeg hd s hs ?_
  have hqle : Fintype.card k ≤ Fintype.card k ^ s := by
    have h := pow_le_pow_right' (by omega : 1 ≤ Fintype.card k) hs
    simpa using h
  calc 2 * g + 2 ≤ Fintype.card k := hq
    _ ≤ Fintype.card k ^ s := hqle
    _ = p ^ (m * s) := by rw [hcardk, pow_mul]

/-- **偶数层的 Bombieri 界（阈值 `S` 的最终版本）**：`#k` 太小时可从更高层起步。 -/
theorem BQ_two_mul_le_of_bombieri_gen_eventual {f : k[X]} {d g S : ℕ} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hdeg : f.natDegree = d) (hd : d = 2 * g + 1)
    (hS : 2 * g + 2 ≤ p ^ (m * S)) {s : ℕ} (hs : S ≤ s) (hs1 : 1 ≤ s) :
    ‖BQ (chiResC f) (2 * s)‖ ≤ (3 * g + 2) * (Fintype.card k : ℝ) ^ s := by
  refine BQ_two_mul_le_of_bombieri_gen_pow hp2 hcardk hdeg hd s hs1 ?_
  have hle : p ^ (m * S) ≤ p ^ (m * s) := by
    refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_
    exact Nat.mul_le_mul_left m hs
  exact hS.trans hle

end EvenLayerGen

end FormalDerivativeRiemann
