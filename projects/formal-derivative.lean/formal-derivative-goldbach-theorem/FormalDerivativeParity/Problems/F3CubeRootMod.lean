import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

/-!
# 不可约模下的立方根

$\mathbb F_3[X]/(g)$（$g$ 首一不可约）是有限域。立方映射 $x\mapsto x^3$ 在域上单射
（$x^3=y^3\Rightarrow(x-y)^3=0\Rightarrow x=y$），有限域上单射即满射。因此每个剩余类
都有立方根：对任意 $p$，存在 $r$ 使 $g\mid r^3-p$。

这是 CRT 模板不可能性定理的第一个算术输入。
-/

namespace FormalDerivativeParity

open Polynomial

set_option linter.style.haveILetI false

/-- **不可约模下的立方根存在性**：$g$ 首一不可约时，对任意 $p$ 存在 $r$
使 $g\mid r^3-p$。 -/
theorem exists_cube_sub_dvd_of_irreducible {g p : (ZMod 3)[X]} (hg : Irreducible g)
    (hgmon : g.Monic) : ∃ r : (ZMod 3)[X], g ∣ r ^ 3 - p := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Irreducible g) := ⟨hg⟩
  haveI : Module.Finite (ZMod 3) (AdjoinRoot g) := hgmon.finite_adjoinRoot
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 3)
  haveI : CharP (AdjoinRoot g) 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  have hinj : Function.Injective fun x : AdjoinRoot g => x ^ 3 := by
    intro x y hxy
    change x ^ 3 = y ^ 3 at hxy
    have hsub : (x - y) ^ 3 = 0 := by
      rw [sub_pow_char, hxy, sub_self]
    have hzero : x - y = 0 := eq_zero_of_pow_eq_zero hsub
    exact sub_eq_zero.mp hzero
  have hsurj : Function.Surjective fun x : AdjoinRoot g => x ^ 3 :=
    Finite.surjective_of_injective hinj
  obtain ⟨z, hz⟩ := hsurj (AdjoinRoot.mk g p)
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨r, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero (f := g) (g := r ^ 3 - p), map_sub, map_pow]
  exact sub_eq_zero.mpr hz

end FormalDerivativeParity
