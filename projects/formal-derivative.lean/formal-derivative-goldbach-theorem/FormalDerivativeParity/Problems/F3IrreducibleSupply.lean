import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

/-!
# $\mathbb F_3$ 上任意次数的首一不可约多项式供给

模板不可能性定理（固定候选清单必被 CRT 反例击败）需要一批两两互素、总次数可控的
模数。本模块证明：

* `exists_monic_irreducible_natDegree`：对每个 $d>0$，$\mathbb F_3$ 上存在 $d$ 次首一不可约
  多项式（取 $\mathbb F_{3^d}$ 的本原元的最小多项式）；
* `irreducible_coprime_of_natDegree_ne`：首一不可约且次数不同 $\Rightarrow$ 互素；
* `exists_coprime_irreducible_family`：对任意 $t$，存在 $t$ 个两两互素的首一不可约
  多项式，次数分别为 $1,2,\dots,t$（总次数 $t(t+1)/2$）。
-/

namespace FormalDerivativeParity

open Polynomial

set_option linter.style.haveILetI false

/-- **任意正次数不可约多项式的存在性**：取 $\mathbb F_{3^d}$ 的本原元 $\alpha$，
其最小多项式次数为 $d$。 -/
theorem exists_monic_irreducible_natDegree (d : ℕ) (hd : 0 < d) :
    ∃ g : (ZMod 3)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = d := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let E := FiniteField.Extension (ZMod 3) 3 d
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot (ZMod 3) E
  have hint : IsIntegral (ZMod 3) α := IsIntegral.of_finite (ZMod 3) α
  refine ⟨minpoly (ZMod 3) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  have hfr : Module.finrank (ZMod 3) (IntermediateField.adjoin (ZMod 3) ({α} : Set E)) =
      (minpoly (ZMod 3) α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hfrE : Module.finrank (ZMod 3) E = d := by
    have h := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := d)
    simpa using h
  rw [← hfr, hα, IntermediateField.finrank_top']
  exact hfrE

/-- 首一不可约且次数不同的两个多项式互素。 -/
theorem irreducible_coprime_of_natDegree_ne {g h : (ZMod 3)[X]}
    (hg : Irreducible g) (hgmon : g.Monic) (hh : Irreducible h) (hhmon : h.Monic)
    (hd : g.natDegree ≠ h.natDegree) : IsCoprime g h := by
  rw [hg.coprime_iff_not_dvd]
  intro hdvd
  have hassoc : Associated g h := hg.associated_of_dvd hh hdvd
  exact hd (by rw [eq_of_monic_of_associated hgmon hhmon hassoc])

/-- **互素不可约族供给**：对任意 $t$，存在次数分别为 $1,\dots,t$ 的两两互素首一不可约
多项式族。 -/
theorem exists_coprime_irreducible_family (t : ℕ) :
    ∃ L : Fin t → (ZMod 3)[X],
      (∀ i, (L i).Monic ∧ Irreducible (L i)) ∧
      (∀ i, (L i).natDegree = (i : ℕ) + 1) ∧
      (∀ i j, i ≠ j → IsCoprime (L i) (L j)) := by
  classical
  choose L hL using fun i : Fin t =>
    exists_monic_irreducible_natDegree ((i : ℕ) + 1) (Nat.succ_pos _)
  refine ⟨L, fun i => ⟨(hL i).1, (hL i).2.1⟩, fun i => (hL i).2.2, ?_⟩
  intro i j hij
  refine irreducible_coprime_of_natDegree_ne (hL i).2.1 (hL i).1 (hL j).2.1 (hL j).1 ?_
  rw [(hL i).2.2, (hL j).2.2]
  exact Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hij)

end FormalDerivativeParity
