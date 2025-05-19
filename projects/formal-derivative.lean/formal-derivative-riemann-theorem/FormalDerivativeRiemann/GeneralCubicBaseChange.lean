import FormalDerivativeRiemann.GeneralCubicZetaGen
import FormalDerivativeRiemann.GeneralCubicL
import Mathlib.FieldTheory.Finite.Extension

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 不可约三次模在三次常域扩张上的分裂与 `A_2=q³`

设 `k` 是奇特征有限域，`f` 是首一不可约三次多项式，`K` 是 `k` 的
三次扩张（`#K=(#k)³`，例如 `FiniteField.Extension k p 3`）。本文件证明：

* `splits_cubic_map`：`f` 在 `K` 上分裂（三次不可约的分裂域是 `F_{q³}`）；
* `exists_roots_cubic`：存在互异 `a,b,c∈K` 使
  `f.map (algebraMap k K) = (X-a)(X-b)(X-c)`；
* `AQ_two_of_splits_cubic`：`AQ (chiResC f_K) 2 = #K`。

这是常域基变换路线中 `A_2=q³` 的一侧；下一块是点数恒等式与幂级数基变换。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

section Splitting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- 首一不可约三次 `f` 在三次扩张 `K` 上分裂。 -/
theorem splits_cubic_map (hcard : Fintype.card K = Fintype.card k ^ 3)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 3) :
    (f.map (algebraMap k K)).Splits := by
  classical
  have hdvd : f ∣ (X : k[X]) ^ Fintype.card K - X := by
    have h1 : Nat.card k ^ 3 = Fintype.card K := by
      rw [Nat.card_eq_fintype_card, hcard]
    have h2 : f ∣ (X : k[X]) ^ (Nat.card k ^ 3) - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hdeg])
    rwa [h1] at h2
  have hnd : ((X : K[X]) ^ Fintype.card K - X) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
  refine (splits_X_pow_card_sub_X_map (k := k) (K := K)).of_dvd ?_ ?_
  · have e : map (algebraMap k K) ((X : k[X]) ^ Fintype.card K - X)
        = (X : K[X]) ^ Fintype.card K - X := by simp
    rw [e]; exact hnd
  · have h := map_dvd (algebraMap k K) hdvd
    simpa [map_sub, map_pow] using h

/-- 首一不可约三次 `f` 在三次扩张 `K` 上有三个互异根，且完全分解。 -/
theorem exists_roots_cubic (hcard : Fintype.card K = Fintype.card k ^ 3)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 3) :
    ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      f.map (algebraMap k K) = (X - C a) * (X - C b) * (X - C c) := by
  classical
  have hsplit : (f.map (algebraMap k K)).Splits := splits_cubic_map hcard hf hirr hdeg
  have hsep : f.Separable := PerfectField.separable_of_irreducible hirr
  have hnod : (f.map (algebraMap k K)).roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (f := algebraMap k K) hsep)
  have hcard3 : (f.map (algebraMap k K)).roots.card = 3 := by
    rw [← hsplit.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap k K).injective, hdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard3
  have hfac : f.map (algebraMap k K) = (X - C a) * (X - C b) * (X - C c) := by
    rw [hsplit.eq_prod_roots_of_monic (hf.map (algebraMap k K)), habc]
    simp [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
  have hnd' : ({a, b, c} : Multiset K).Nodup := by
    rw [← habc]; exact hnod
  have ha : a ∉ ({b, c} : Multiset K) := (Multiset.nodup_cons.mp hnd').1
  have hbc' : ({b, c} : Multiset K).Nodup := (Multiset.nodup_cons.mp hnd').2
  have hb : b ∉ ({c} : Multiset K) := (Multiset.nodup_cons.mp hbc').1
  refine ⟨a, b, c, ?_, ?_, ?_, hfac⟩
  · intro h; exact ha (by rw [h]; simp)
  · intro h; exact ha (by rw [h]; simp)
  · intro h; exact hb (by rw [h]; simp)

/-- 在三次扩张 `K` 上，分裂三次 `chiResC` 的二次系数为 `#K`。 -/
theorem AQ_two_of_splits_cubic (hcard : Fintype.card K = Fintype.card k ^ 3)
    {f : k[X]} (hf : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    AQ (chiResC (f.map (algebraMap k K))) 2 = (Fintype.card K : ℂ) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ :=
    exists_roots_cubic hcard hf hirr hdeg
  have hkK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  have hchi : chiResC (f.map (algebraMap k K)) = chiQCabc a b c := by
    rw [hfac]
    funext P
    exact chiResC_split a b c P
  rw [hchi]
  exact AQabc_two hab hac hbc hkK

end Splitting

end FormalDerivativeRiemann
