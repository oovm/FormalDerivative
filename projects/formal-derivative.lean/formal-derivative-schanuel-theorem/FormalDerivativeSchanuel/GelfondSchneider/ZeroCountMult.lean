import FormalDerivativeSchanuel.SixExponentials.NormalizeOn
import FormalDerivativeSchanuel.SixExponentials.RolleZeros
import FormalDerivativeSchanuel.SixExponentials.ExpInterpolation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gelfond–Schneider：带重数的零点计数

第一个逻辑块：把六指数线的零点计数从"互异零点"升级为"按重数计"。

若 \(f(t)=\sum_{i\in s}c_i\mathrm{e}^{\mu_i t}\) 的频率互异、系数非零，
则 \(f\) 的实零点按重数计至多 \(\#s-1\) 个：对任意有限点集 `pts`，
若每个 \(p\) 处所有阶小于 `mult p` 的导数取零，则 \(\sum_{p\in pts} \operatorname{mult} p\leqslant \#s-1\)。

归纳骨架沿用六指数线：除以 \(\mathrm{e}^{\mu_a t}\) 不改变零点重数
（三角 Leibniz 论证，`hasZeroMultAt_normalizeExpSumOn_iff`）；
求导后原节点保留 \(\sum(r_p-1)\) 个零点，Rolle 定理在相邻节点间补
\(\#P-1\) 个单零点；两个点集不相交，并集即新配置，总重数 \(\sum r_p-1\)。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Finset
open SixExponentials

/-- 零点重数：\(f\) 在 \(x\) 处所有阶小于 \(r\) 的迭代导数取零。 -/
def hasZeroMultAt (f : ℝ → ℝ) (x : ℝ) (r : ℕ) : Prop :=
  ∀ j < r, iteratedDeriv j f x = 0

/-- 有限指数和任意阶连续可微。 -/
theorem contDiff_expSumOn {ι : Type*} (s : Finset ι) (μ c : ι → ℝ) (n : ℕ∞) :
    ContDiff ℝ n (expSumOn s μ c) := by
  unfold expSumOn
  refine ContDiff.sum (f := fun i u => c i * Real.exp (μ i * u)) ?_
  intro i _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- 指数和的迭代导数公式。 -/
theorem iteratedDeriv_expSumOn {ι : Type*} (s : Finset ι) (μ c : ι → ℝ) (n : ℕ) :
    iteratedDeriv n (expSumOn s μ c) =
      fun t => ∑ i ∈ s, c i * μ i ^ n * Real.exp (μ i * t) := by
  induction n with
  | zero =>
      rw [iteratedDeriv_zero]
      funext t
      simp only [expSumOn, pow_zero, mul_one]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h1 : ∀ i ∈ s,
          HasDerivAt (fun u : ℝ => c i * μ i ^ n * Real.exp (μ i * u))
            (c i * μ i ^ n * (μ i * Real.exp (μ i * t))) t :=
        fun i _ => hasDerivAt_exp_mul (μ i) (c i * μ i ^ n) t
      have h2 := HasDerivAt.sum h1
      have h3 : (fun t => ∑ i ∈ s, c i * μ i ^ n * Real.exp (μ i * t)) =
          (∑ i ∈ s, fun u => c i * μ i ^ n * Real.exp (μ i * u)) := by
        funext t
        simp [Finset.sum_apply]
      rw [h3, h2.deriv]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-- 乘以非零指数因子不减少零点重数（正向，逐阶 Leibniz）。 -/
theorem hasZeroMultAt.mul_exp {a : ℝ} {f : ℝ → ℝ} (x : ℝ)
    (hf : ∀ (n : ℕ∞), ContDiffAt ℝ n f x) (r : ℕ) (h : hasZeroMultAt f x r) :
    hasZeroMultAt (fun t => Real.exp (-(a * t)) * f t) x r := by
  intro j hj
  have hu : ContDiff ℝ j (fun t : ℝ => Real.exp (-(a * t))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
  rw [show (fun t => Real.exp (-(a * t)) * f t) =
      (fun t : ℝ => Real.exp (-(a * t))) * f from rfl,
    iteratedDeriv_mul hu.contDiffAt (hf j)]
  refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  rw [Finset.mem_range] at hi
  exact h (j - i) (by omega)

/-- 乘以非零指数因子不增加零点重数（反向，强归纳三角消去）。 -/
theorem hasZeroMultAt.mul_exp_inv {a : ℝ} {f : ℝ → ℝ} (x : ℝ)
    (hf : ∀ (n : ℕ∞), ContDiffAt ℝ n f x) (r : ℕ)
    (h : hasZeroMultAt (fun t => Real.exp (-(a * t)) * f t) x r) :
    hasZeroMultAt f x r := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    have hu : ContDiff ℝ j (fun t : ℝ => Real.exp (-(a * t))) :=
      Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
    have h_r := h j hj
    rw [show (fun t => Real.exp (-(a * t)) * f t) =
        (fun t : ℝ => Real.exp (-(a * t))) * f from rfl,
      iteratedDeriv_mul hu.contDiffAt (hf j)] at h_r
    rw [Finset.sum_range_succ'] at h_r
    have hres : ∑ i ∈ Finset.range j, j.choose (i + 1) *
        iteratedDeriv (i + 1) (fun t : ℝ => Real.exp (-(a * t))) x *
        iteratedDeriv (j - (i + 1)) f x = 0 :=
      Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
        (IH (j - (i + 1)) (by rw [Finset.mem_range] at hi; omega) (by omega))
    rw [hres, zero_add] at h_r
    have h0 : j.choose 0 *
        iteratedDeriv 0 (fun t : ℝ => Real.exp (-(a * t))) x *
        iteratedDeriv (j - 0) f x = Real.exp (-(a * x)) * iteratedDeriv j f x := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero]
    rw [h0] at h_r
    exact (mul_eq_zero.mp h_r).resolve_left (Real.exp_ne_zero _)

/-- 归一化不改变零点重数。 -/
theorem hasZeroMultAt_normalizeExpSumOn_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (μ c : ι → ℝ) (i0 : ι) (x : ℝ) (r : ℕ) :
    hasZeroMultAt (normalizeExpSumOn s μ c i0) x r ↔
      hasZeroMultAt (expSumOn s μ c) x r := by
  unfold normalizeExpSumOn
  refine ⟨hasZeroMultAt.mul_exp_inv (f := expSumOn s μ c) x ?_ r,
    hasZeroMultAt.mul_exp (f := expSumOn s μ c) x ?_ r⟩
  · intro n
    exact (contDiff_expSumOn s μ c n).contDiffAt
  · intro n
    exact (contDiff_expSumOn s μ c n).contDiffAt

/-- **带重数的零点计数**。非零有限指数和的实零点按重数计至多 \(\#s-1\) 个。 -/
theorem expSum_zero_count_mult {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) :
    ∀ (μ c : ι → ℝ), s.Nonempty →
      (∀ i ∈ s, ∀ j ∈ s, μ i = μ j → i = j) →
      (∀ i ∈ s, c i ≠ 0) →
      ∀ (pts : Finset ℝ) (mult : ℝ → ℕ),
        (∀ p ∈ pts, hasZeroMultAt (expSumOn s μ c) p (mult p)) →
        (∀ p, p ∉ pts → mult p = 0) →
        ∑ p ∈ pts, mult p ≤ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro μ c hs
      exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      intro μ c _ hμ hc pts mult hz hzero
      rw [Finset.card_insert_of_notMem ha]
      -- 删去重数为零的点，总重数不变
      let P : Finset ℝ := pts.filter (fun p => 1 ≤ mult p)
      have hsumP : ∑ p ∈ P, mult p = ∑ p ∈ pts, mult p := by
        rw [show P = pts.filter (fun p => 1 ≤ mult p) from rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : 1 ≤ mult p
        · simp [hp]
        · have h0 : mult p = 0 := by omega
          simp [hp, h0]
      by_cases hP : P = ∅
      · -- 所有重数为零
        have hsum0 : ∑ p ∈ pts, mult p = 0 := by
          rw [← hsumP, hP, Finset.sum_empty]
        omega
      · -- 非空：按值排序枚举
        have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
        obtain ⟨N, hN⟩ : ∃ N, P.card = N + 1 := ⟨P.card - 1, by
          rw [Nat.sub_add_cancel (Finset.card_pos.mpr hPne)]⟩
        let e : Fin (N + 1) ≃o P := P.orderIsoOfFin hN
        set t : Fin (N + 1) → ℝ := fun k => (e k : ℝ) with ht_def
        have ht_mono : StrictMono t := fun _ _ h => e.strictMono h
        have hPsub : P ⊆ pts := Finset.filter_subset _ pts
        -- 归一化：g 与 f 零点重数相同
        let g : ℝ → ℝ := normalizeExpSumOn (insert a s) μ c a
        have hz_g : ∀ k, hasZeroMultAt g (t k) (mult (t k)) := by
          intro k
          exact (hasZeroMultAt_normalizeExpSumOn_iff (insert a s) μ c a (t k)
            (mult (t k))).mpr (hz (t k) (hPsub (e k).property))
        by_cases hs' : s.Nonempty
        · -- 至少两项：Rolle + 合并配置 + 归纳
          have hzero_g : ∀ k, g (t k) = 0 := by
            intro k
            have h1 : 1 ≤ mult (t k) :=
              (Finset.mem_filter.mp (e k).property).2
            simpa [iteratedDeriv_zero] using hz_g k 0 h1
          obtain ⟨cpts, hc_int, hc0⟩ :=
            exists_deriv_zero_between (continuous_normalizeExpSumOn (insert a s) μ c a)
              ht_mono hzero_g
          have hc_mono : StrictMono cpts := strictMono_of_mem_Ioo ht_mono hc_int
          set ν : ι → ℝ := fun i => μ i - μ a with hν
          set d : ι → ℝ := fun i => c i * (μ i - μ a) with hd
          have hν_inj : ∀ i ∈ s, ∀ j ∈ s, ν i = ν j → i = j := by
            intro i hi j hj hij
            apply hμ i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
            dsimp [ν] at hij
            linarith
          have hd_nz : ∀ i ∈ s, d i ≠ 0 := by
            intro i hi
            have hci : c i ≠ 0 := hc i (Finset.mem_insert_of_mem hi)
            have hμi : μ i - μ a ≠ 0 := by
              intro hzero
              have hia : i = a := hμ i (Finset.mem_insert_of_mem hi) a
                (Finset.mem_insert_self a s) (sub_eq_zero.mp hzero)
              exact ha (hia ▸ hi)
            exact mul_ne_zero hci hμi
          have hderiv : deriv g = expSumOn s ν d := by
            funext u
            rw [HasDerivAt.deriv (hasDerivAt_normalizeExpSumOn (insert a s) μ c a
              (Finset.mem_insert_self a s) u)]
            rw [Finset.erase_insert ha]
            simp only [expSumOn, ν, d]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          -- 合并配置：P ∪ Rolle 点集
          let C : Finset ℝ := Finset.image cpts Finset.univ
          have hCcard : C.card = N := by
            rw [Finset.card_image_of_injective _ (StrictMono.injective hc_mono),
              Finset.card_univ, Fintype.card_fin]
          have hdisj : Disjoint P C := by
            rw [Finset.disjoint_left]
            intro p hpP hpC
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hpC
            obtain ⟨j, hj⟩ := (e.toEquiv).surjective ⟨p, hpP⟩
            have hje : (e j : ℝ) = p := by simpa using congrArg Subtype.val hj
            have h1 := hc_int k
            rw [hk, ← hje] at h1
            -- t (castSucc k) < t j < t (succ k) 与严格递增矛盾
            have hkj : (Fin.castSucc k : Fin (N + 1)) < j := ht_mono.lt_iff_lt.mp h1.1
            have hjk : j < Fin.succ k := ht_mono.lt_iff_lt.mp h1.2
            have hv1 : (Fin.castSucc k : Fin (N + 1)).val < j.val := Fin.lt_def.mp hkj
            have hv2 : j.val < (Fin.succ k : Fin (N + 1)).val := Fin.lt_def.mp hjk
            rw [Fin.val_castSucc] at hv1
            rw [Fin.val_succ] at hv2
            omega
          let m2 : ℝ → ℕ := fun p =>
            if h : p ∈ P then mult p - 1 else if h : p ∈ C then 1 else 0
          have hsum_union : ∑ p ∈ P ∪ C, m2 p = ∑ p ∈ P, (mult p - 1) + N := by
            rw [Finset.sum_union hdisj]
            have h1 : ∑ p ∈ P, m2 p = ∑ p ∈ P, (mult p - 1) :=
              Finset.sum_congr rfl fun p hp => dif_pos hp
            have h2 : ∑ p ∈ C, m2 p = N := by
              have h2a : ∑ p ∈ C, m2 p = ∑ p ∈ C, (1 : ℕ) :=
                Finset.sum_congr rfl (fun p hp => by
                  have hpP : p ∉ P := fun h => (Finset.disjoint_left.mp hdisj h) hp
                  simp only [m2, dif_neg hpP, dif_pos hp])
              rw [h2a, ← Finset.card_eq_sum_ones, hCcard]
            rw [h1, h2]
          have hsplit : ∑ p ∈ P, mult p = ∑ p ∈ P, (mult p - 1) + (N + 1) := by
            have h1 : ∀ p ∈ P, mult p = (mult p - 1) + 1 := fun p hp =>
              (Nat.sub_add_cancel ((Finset.mem_filter.mp hp).2)).symm
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
              ← Finset.card_eq_sum_ones, hN]
          -- 并集配置满足导数的零点重数条件
          have hz_union : ∀ p ∈ P ∪ C, hasZeroMultAt (deriv g) p (m2 p) := by
            intro p hp
            by_cases hpP : p ∈ P
            · have h1 : m2 p = mult p - 1 := dif_pos hpP
              rw [h1]
              obtain ⟨j, hj⟩ := (e.toEquiv).surjective ⟨p, hpP⟩
              have hje : t j = p := by simpa [t] using congrArg Subtype.val hj
              intro l hl
              rw [← hje] at hl ⊢
              rw [← iteratedDeriv_succ']
              have h2 : 1 ≤ mult (t j) := by
                rw [hje]; exact (Finset.mem_filter.mp hpP).2
              exact hz_g j (l + 1) (by omega)
            · have hpC : p ∈ C := (Finset.mem_union.mp hp).resolve_left hpP
              have h1 : m2 p = 1 := by simp only [m2, dif_neg hpP, dif_pos hpC]
              rw [h1]
              intro l hl
              rw [Nat.lt_one_iff] at hl
              subst hl
              rw [iteratedDeriv_zero]
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
                ((Finset.mem_union.mp hp).resolve_left hpP)
              exact hc0 k
          have hz_IH : ∀ p ∈ P ∪ C, hasZeroMultAt (expSumOn s ν d) p (m2 p) := by
            intro p hp
            rw [← hderiv]
            exact hz_union p hp
          have hm2out : ∀ p, p ∉ P ∪ C → m2 p = 0 := by
            intro p hp
            simp only [m2]
            rw [dif_neg (fun h => hp (Finset.mem_union_left C h)),
              dif_neg (fun h => hp (Finset.mem_union_right P h))]
          have hle := ih ν d hs' hν_inj hd_nz (P ∪ C) m2 hz_IH hm2out
          have hchain : ∑ p ∈ pts, mult p = ∑ p ∈ P ∪ C, m2 p + 1 := by
            calc ∑ p ∈ pts, mult p = ∑ p ∈ P, mult p := hsumP.symm
              _ = ∑ p ∈ P, (mult p - 1) + (N + 1) := hsplit
              _ = ∑ p ∈ P ∪ C, m2 p + 1 := by
                rw [hsum_union]
                omega
          have hcard : 1 ≤ s.card := Finset.card_pos.mpr hs'
          omega
        · -- 单项：指数和处处非零
          have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hs0
          obtain ⟨p, hp⟩ := hPne
          have hp' : p ∈ pts := hPsub hp
          have h1 : 1 ≤ mult p := (Finset.mem_filter.mp hp).2
          have hz0 := hz p hp' 0 h1
          rw [iteratedDeriv_zero] at hz0
          have hterm : expSumOn (insert a ∅) μ c p = c a * Real.exp (μ a * p) := by
            simp [expSumOn]
          rw [hterm] at hz0
          exact absurd hz0 (mul_ne_zero (hc a (by simp)) (Real.exp_ne_zero _))

end GelfondSchneider
end FormalDerivativeSchanuel
