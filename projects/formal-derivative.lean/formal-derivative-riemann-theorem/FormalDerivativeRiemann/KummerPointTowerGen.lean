import FormalDerivativeRiemann.KummerCubicNonSplit
import FormalDerivativeRiemann.KummerPointBridge
import FormalDerivativeRiemann.TowerGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 仿射点数的塔层搬运（逻辑块 S44）

* `NaffK_map_ringEquiv`：沿环同构搬运 `y^m = D(x)` 的仿射点数；
* `NaffK_tower_eq_gen`：`#K = k^N` 时，`K` 的 `r` 次扩张上的点数等于
  `k` 的 `N*r` 次扩张上的点数（任意 `m`）。

这是非分裂底域偶数层的记账工具：取 `N = 2`，即可把 `F_{q²}` 上
BQ 桥给出的偶数层误差搬回底域的第 `2r` 层。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

/-- 沿环同构搬运 Kummer 仿射点数（任意 `m`）。 -/
theorem NaffK_map_ringEquiv {F F' : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field F'] [Fintype F'] [DecidableEq F']
    (σ : F ≃+* F') (m : ℕ) (g : F[X]) :
    NaffK m g = NaffK m (g.map σ.toRingHom) := by
  classical
  have key : ∀ x : F, σ (g.eval x) = (g.map σ.toRingHom).eval (σ x) := by
    intro x
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply σ.toRingHom x).symm
  unfold NaffK
  apply Finset.card_bij (fun p (_ : p ∈ Finset.univ.filter
      (fun p : F × F => p.2 ^ m = g.eval p.1)) => (σ p.1, σ p.2))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    show (σ p.2) ^ m = (g.map σ.toRingHom).eval (σ p.1)
    rw [← key, ← hp.2, map_pow]
  · intro p _ q _ hpq
    exact Prod.ext (σ.injective (congrArg Prod.fst hpq))
      (σ.injective (congrArg Prod.snd hpq))
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hx := key (σ.symm q.1)
    rw [RingEquiv.apply_symm_apply] at hx
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show (σ.symm q.2) ^ m = g.eval (σ.symm q.1)
      calc (σ.symm q.2) ^ m = σ.symm (q.2 ^ m) := (map_pow σ.symm q.2 m).symm
        _ = σ.symm ((g.map σ.toRingHom).eval q.1) := by rw [hq.2]
        _ = g.eval (σ.symm q.1) := by rw [← hx, RingEquiv.symm_apply_apply]
    · exact Prod.ext (RingEquiv.apply_symm_apply σ q.1)
        (RingEquiv.apply_symm_apply σ q.2)

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **任意 `m` 的塔层点数对齐**：`#K = k^N` 时，`K` 的 `r` 次扩张上的
`y^m = D` 点数等于 `k` 的 `N*r` 次扩张上的点数。 -/
theorem NaffK_tower_eq_gen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra k K] [CharP K p] {N : ℕ} [NeZero N]
    (hcardK : Fintype.card K = Fintype.card k ^ N) (r : ℕ) [NeZero r]
    (m : ℕ) {D : k[X]} :
    NaffK (F := FiniteField.Extension K p r) m
        ((D.map (algebraMap k K)).map (algebraMap K (FiniteField.Extension K p r)))
      = NaffK (F := FiniteField.Extension k p (N * r)) m
        (D.map (algebraMap k (FiniteField.Extension k p (N * r)))) := by
  classical
  letI : Algebra k (FiniteField.Extension K p r) :=
    ((algebraMap K (FiniteField.Extension K p r)).comp
      (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K (FiniteField.Extension K p r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfr : Module.finrank k (FiniteField.Extension K p r) = N * r := by
    haveI : Module.Finite k (FiniteField.Extension K p r) := .of_finite
    apply Nat.pow_right_injective (a := Nat.card k) (by
      rw [Nat.card_eq_fintype_card]
      have := Fintype.one_lt_card (α := k)
      omega)
    change Nat.card k ^ Module.finrank k (FiniteField.Extension K p r)
      = Nat.card k ^ (N * r)
    rw [← Module.natCard_eq_pow_finrank (K := k)
      (V := FiniteField.Extension K p r)]
    rw [FiniteField.natCard_extension (k := K) (p := p) (n := r),
      show Nat.card K = Nat.card k ^ N by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardK],
      Nat.pow_mul]
  let e : FiniteField.Extension K p r ≃ₐ[k]
      FiniteField.Extension k p (N * r) :=
    FiniteField.algEquivExtension (k := k) (p := p) (n := N * r)
      (FiniteField.Extension K p r) hfr
  have hpoly : ((D.map (algebraMap k K)).map
        (algebraMap K (FiniteField.Extension K p r))).map e.toRingHom
      = D.map (algebraMap k (FiniteField.Extension k p (N * r))) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext (fun c => e.commutes c)
  calc NaffK (F := FiniteField.Extension K p r) m
        ((D.map (algebraMap k K)).map (algebraMap K (FiniteField.Extension K p r)))
      = NaffK (F := FiniteField.Extension k p (N * r)) m
          (((D.map (algebraMap k K)).map
            (algebraMap K (FiniteField.Extension K p r))).map e.toRingHom) :=
        NaffK_map_ringEquiv e.toRingEquiv m _
    _ = NaffK (F := FiniteField.Extension k p (N * r)) m
          (D.map (algebraMap k (FiniteField.Extension k p (N * r)))) := by rw [hpoly]

end Kummer
end FormalDerivativeRiemann
