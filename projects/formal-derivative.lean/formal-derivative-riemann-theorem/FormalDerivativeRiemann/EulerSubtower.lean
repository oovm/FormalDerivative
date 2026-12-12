import FormalDerivativeRiemann.EigenvalueProductRigidity

/-!
# 一般位置 ζ：固定倍数层的最终估计足以控制全部逆根

把阈值吸收到步长。先对带重数谱整体取幂，再用原有幂和与总乘积定理。
即使不同逆根取幂后重合，也不合并两项。
-/

namespace FormalDerivativeRiemann

open scoped Polynomial RatFunc

set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem norm_eq_sqrt_of_subtower_and_prod {s : Multiset ℂ} {q C : ℝ} {g d N : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C) (hd : 0 < d)
    (hcard : s.card = 2 * g) (hprod : ‖s.prod‖ = q ^ g)
    (hS : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      ‖(s.map fun c => c ^ (d*n)).sum‖ ≤ C * (Real.sqrt q) ^ (d*n)) :
    ∀ c ∈ s, ‖c‖ = Real.sqrt q := by
  let a := N + 1
  let m := d * a
  have hm : 0 < m := Nat.mul_pos hd (Nat.succ_pos N)
  let t := s.map (fun c => c ^ m)
  have htc : t.card = 2 * g := by simp [t, hcard]
  have htp : t.prod = s.prod ^ m := by
    change (s.map fun c => (id c) ^ m).prod = s.prod ^ m
    rw [Multiset.prod_map_pow, Multiset.map_id]
  have ht : ‖t.prod‖ = (q ^ m) ^ g := by
    rw [htp, norm_pow, hprod, ← pow_mul, ← pow_mul, Nat.mul_comm g m]
  have hs (r : ℕ) (hr : 1 ≤ r) :
      ‖(t.map fun c => c ^ r).sum‖ ≤ C * (Real.sqrt (q^m)) ^ r := by
    have hn : N + 1 ≤ a*r := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hr
    have h := hS (a*r) (by omega) (by omega)
    rw [← Nat.mul_assoc] at h
    rw [sqrt_pow_nat hq.le, ← pow_mul]
    simpa only [t, Multiset.map_map, Function.comp_def, ← pow_mul] using h
  have hall := norm_eq_sqrt_of_powerSum_and_prod (pow_pos hq m) hC htc ht hs
  intro c hc
  have h := hall (c ^ m) (Multiset.mem_map.mpr ⟨c, hc, rfl⟩)
  rw [norm_pow, sqrt_pow_nat hq.le] at h
  exact (pow_left_inj₀ (norm_nonneg c) (Real.sqrt_nonneg q) hm.ne').mp h

namespace GeneralFunctionField

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 只读首项与次数，不要求整条函数方程；点数估计只用于 d 的充分大倍数。 -/
theorem eulerZeta_norm_of_subtower {s : Multiset ℂ} {g d N : ℕ} {A : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (hlead : ‖(eulerNumeratorPoly s).leadingCoeff‖ = (Fintype.card F : ℝ) ^ g)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      ‖eulerB F K (d*n) - ((Fintype.card F : ℂ) ^ (d*n) + 1)‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ (d*n)) :
    ∀ c ∈ s, ‖c‖ = Real.sqrt (Fintype.card F : ℝ) := by
  have hcard : s.card = 2 * g := (natDegree_eulerNumeratorPoly s hzero).symm.trans hdeg
  apply norm_eq_sqrt_of_subtower_and_prod (N := N) (by positivity) hA hd hcard
    (prod_norm_eq_of_leadingCoeff_eulerNumeratorPoly hzero hlead)
  intro n hn hn1
  have h := hpoint n hn hn1
  rw [eulerB_eq_eigen_of_placeZetaSer_eq_closedForm F K hZeta (d*n) (Nat.mul_pos hd hn1),
    sub_right_comm, sub_self, zero_sub, norm_neg] at h
  exact h

theorem eulerZeta_critical_line_of_subtower {s : Multiset ℂ} {g d N : ℕ} {A : ℝ} {u t : ℂ}
    (hd : 0 < d) (hA : 0 ≤ A) (hzero : ∀ c ∈ s, c ≠ 0)
    (hdeg : (eulerNumeratorPoly s).natDegree = 2 * g)
    (hlead : ‖(eulerNumeratorPoly s).leadingCoeff‖ = (Fintype.card F : ℝ) ^ g)
    (hZeta : placeZetaSer F K =
      eulerNumerator s * geomOne * geomGeom (Fintype.card F : ℂ))
    (hpoint : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      ‖eulerB F K (d*n) - ((Fintype.card F : ℂ) ^ (d*n) + 1)‖ ≤
        A * (Real.sqrt (Fintype.card F : ℝ)) ^ (d*n))
    (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : placeZetaFun s (Fintype.card F : ℂ) u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-t)) :
    t.re = 1 / 2 := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  exact placeZetaFun_critical_line hq
    (eulerZeta_norm_of_subtower hd hA hzero hdeg hlead hZeta hpoint) hu huq hZ hs

end GeneralFunctionField
end FormalDerivativeRiemann
