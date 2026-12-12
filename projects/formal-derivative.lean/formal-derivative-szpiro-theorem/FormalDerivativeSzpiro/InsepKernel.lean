import FormalDerivativeSzpiro.InsepSixfold
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! A nonzero formal derivation on a simple extension of the field of
p-th powers detects exactly the elements outside that subfield. -/
namespace FormalDerivative.Szpiro.Insep
open Polynomial IntermediateField
open scoped Polynomial IntermediateField

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem power_rank (L : Subfield K) {x : K} (hx : x ∉ L) (hxp : x^p ∈ L)
    (hgen : IntermediateField.adjoin L {x} = ⊤) : Module.finrank L K = p := by
  let a : L := ⟨x^p,hxp⟩
  have hir : Irreducible (X^p - C a) := by
    apply irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime)
    intro b hb
    have he : (b:K)^p = x^p := by
      change (algebraMap L K b)^p = algebraMap L K a
      rw [← map_pow,hb]
    exact hx ((frobenius_inj K p he : (b:K) = x) ▸ b.property)
  have he : aeval x (X^p-C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hm : (X^p-C a).Monic := monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
  have hi : IsIntegral L x := ⟨_,hm,he⟩
  have hr := IntermediateField.adjoin.finrank hi
  rw [← minpoly.eq_of_irreducible_of_monic hir he hm,natDegree_sub_C,natDegree_X_pow,hgen] at hr
  have ht := Module.finrank_mul_finrank L (⊤ : IntermediateField L K) K
  rw [IntermediateField.finrank_top,mul_one] at ht
  exact ht.symm.trans hr

theorem kernel_iff (D : K → K) (hD : IsDerivation D) {x : K} (hx : D x ≠ 0)
    (hgen : IntermediateField.adjoin (frobenius K p).fieldRange {x} = ⊤) (y : K) :
    D y = 0 ↔ ∃ z : K, z^p = y := by
  let L := (frobenius K p).fieldRange
  have vanish (z : K) : D (z^p) = 0 := by
    rw [hD.map_pow,CharP.cast_eq_zero K p,zero_mul,zero_mul]
  have hl (a : L) : D (algebraMap L K a) = 0 := by
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp a.property
    change D (a:K) = 0
    rw [← hz]
    exact vanish z
  have hn : x ∉ L := fun h => hx (hl ⟨x,h⟩)
  have hr := power_rank p L hn (RingHom.mem_fieldRange.mpr ⟨x,rfl⟩) hgen
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime L K
    (hr.symm ▸ (Fact.out : p.Prime))
  constructor
  · intro hy
    rcases hs.eq_bot_or_eq_top (IntermediateField.adjoin L {y}) with hb|ht
    · have hm := mem_adjoin_simple_self L y
      rw [hb,IntermediateField.mem_bot] at hm
      obtain ⟨z,rfl⟩ := hm
      exact RingHom.mem_fieldRange.mp z.property
    · exfalso
      apply hx
      have hm : x ∈ IntermediateField.adjoin L {y} := by rw [ht]; exact IntermediateField.mem_top
      suffices all : ∀ z ∈ IntermediateField.adjoin L {y}, D z = 0 from all x hm
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hy
      | algebraMap z => exact hl z
      | add a b _ _ ha hb => rw [hD.map_add,ha,hb,add_zero]
      | mul a b _ _ ha hb => rw [hD.map_mul,ha,hb,zero_mul,mul_zero,add_zero]
      | inv a _ ha =>
        by_cases h : a = 0
        · rw [h,inv_zero,hD.map_zero]
        · have he := hD.map_mul a a⁻¹
          rw [mul_inv_cancel₀ h,hD.map_one,ha,zero_mul,zero_add] at he
          exact (mul_eq_zero.mp he.symm).resolve_left h
  · rintro ⟨z,rfl⟩
    exact vanish z

end FormalDerivative.Szpiro.Insep
