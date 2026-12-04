import FormalDerivativeRiemann.OddCharEuler

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 环自同构在首一/不可约多项式有限集上的置换（逻辑块 S53）

任意域自同构 `σ` 保持首一性、次数与不可约性，因此

* `Finset.image (Polynomial.map σ) (monicFinsetQ K n) = monicFinsetQ K n`；
* `Finset.image (Polynomial.map σ) (irrMonicFinsetQ K d) = irrMonicFinsetQ K d`。

这是 Frobenius 共轭下 `AQ/BQ` 求和不变性的集合论基础；
尚未声称特征函数本身在 `map σ` 下不变（那需要结式与特征幂的额外计算）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- 域自同构的多项式映射是单射。 -/
theorem map_ringEquiv_injective (σ : K ≃+* K) :
    Function.Injective (fun P : K[X] => P.map σ.toRingHom) := by
  intro P Q h
  exact Polynomial.map_injective σ.toRingHom σ.injective h

/-- 自同构保持不可约性。 -/
theorem irreducible_map_ringEquiv_iff (σ : K ≃+* K) (P : K[X]) :
    Irreducible (P.map σ.toRingHom) ↔ Irreducible P := by
  constructor
  · intro h
    have he : P = (Polynomial.mapEquiv σ.symm) (P.map σ.toRingHom) := by
      have hcomp : (Polynomial.mapEquiv σ.symm) (Polynomial.mapEquiv σ P) = P :=
        (Polynomial.mapEquiv σ).symm_apply_apply P
      exact hcomp.symm
    rw [he]
    exact Irreducible.map (f := Polynomial.mapEquiv σ.symm) h
  · intro h
    exact Irreducible.map (f := Polynomial.mapEquiv σ) h

/-- **首一 `n` 次集合的置换**。 -/
theorem image_map_monicFinsetQ (σ : K ≃+* K) (n : ℕ) :
    Finset.image (fun P : K[X] => P.map σ.toRingHom) (monicFinsetQ (k := K) n)
      = monicFinsetQ (k := K) n := by
  classical
  ext Q
  rw [Finset.mem_image, mem_monicFinsetQ]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_monicFinsetQ] at hP
    exact ⟨hP.1.map σ.toRingHom, by rw [natDegree_map, hP.2]⟩
  · intro hQ
    refine ⟨Q.map σ.symm.toRingHom, ?_, ?_⟩
    · rw [mem_monicFinsetQ]
      exact ⟨hQ.1.map σ.symm.toRingHom, by rw [natDegree_map, hQ.2]⟩
    · rw [Polynomial.map_map]
      have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
        ext x
        exact σ.apply_symm_apply x
      rw [hcomp, Polynomial.map_id]

/-- **不可约首一 `d` 次集合的置换**。 -/
theorem image_map_irrMonicFinsetQ (σ : K ≃+* K) (d : ℕ) :
    Finset.image (fun P : K[X] => P.map σ.toRingHom) (irrMonicFinsetQ (k := K) d)
      = irrMonicFinsetQ (k := K) d := by
  classical
  ext Q
  rw [Finset.mem_image, mem_irrMonicFinsetQ]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_irrMonicFinsetQ] at hP
    exact ⟨hP.1.map σ.toRingHom,
      (irreducible_map_ringEquiv_iff σ P).mpr hP.2.1,
      by rw [natDegree_map, hP.2.2]⟩
  · intro hQ
    refine ⟨Q.map σ.symm.toRingHom, ?_, ?_⟩
    · rw [mem_irrMonicFinsetQ]
      exact ⟨hQ.1.map σ.symm.toRingHom,
        (irreducible_map_ringEquiv_iff σ.symm Q).mpr hQ.2.1,
        by rw [natDegree_map, hQ.2.2]⟩
    · rw [Polynomial.map_map]
      have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
        ext x
        exact σ.apply_symm_apply x
      rw [hcomp, Polynomial.map_id]

end Kummer
end FormalDerivativeRiemann
