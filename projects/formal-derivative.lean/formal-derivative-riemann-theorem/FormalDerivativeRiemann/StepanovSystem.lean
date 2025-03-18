import FormalDerivativeRiemann.StepanovRecursion
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Stepanov 线性系统：维数对消与非零解

对块空间 `S = blockSpace q N b`（`q = #F`），本文件构造线性映射

`Φ : S × S → Π_{j < m} F[X]_{<N+b+2j+1}`，
`(U, V) ↦ ( V_j(U,V) mod (X^q - X) )_{j<m}`，

其中 `V_j` 是 `stepIter` 递推得到的第二分量。由块结构不变式，
每个分量落在次数 `< N + b + 2j + 1` 的子空间中，因此

`finrank(codomain) ≤ Σ_{j<m} (N + b + 2j + 1)`。

当未知数 `2(N+1)(b+1)` 严格大于条件数时，`Φ` 的核非平凡，于是存在非零
`(U, V)` 使所有 `V_j ≡ 0 (mod X^q - X)`。

* `stepLin`、`stepIterLin`：递推的线性版本；
* `blockSpace_coeff_mod`：块空间非零系数的剩余类限制；
* `systemMap`：整组消失条件；
* `exists_vanish_solution`：维数对消给出的非零解。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 步进序列的线性版本 -/

/-- `stepPair` 的线性版本。 -/
noncomputable def stepLin (h m j : ℕ) (f : F[X]) :
    (F[X] × F[X]) →ₗ[F] (F[X] × F[X]) where
  toFun := stepPair h m j f
  map_add' x y := by
    apply Prod.ext
    · simp only [stepPair, Prod.fst_add, derivative_add]
      ring
    · simp only [stepPair, Prod.fst_add, Prod.snd_add, derivative_add]
      ring
  map_smul' a x := by
    apply Prod.ext
    · simp only [stepPair, Prod.smul_fst, Prod.smul_snd, derivative_smul,
        Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, RingHom.id_apply]
      ring
    · simp only [stepPair, Prod.smul_fst, Prod.smul_snd, derivative_smul,
        Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, RingHom.id_apply]
      ring

@[simp] theorem stepLin_apply (h m j : ℕ) (f : F[X]) (x : F[X] × F[X]) :
    stepLin h m j f x = stepPair h m j f x := rfl

/-- 递推序列的线性版本。 -/
noncomputable def stepIterLin (h m : ℕ) (f : F[X]) :
    ℕ → ((F[X] × F[X]) →ₗ[F] (F[X] × F[X]))
  | 0 => LinearMap.id
  | (j + 1) => (stepLin h m j f).comp (stepIterLin h m f j)

theorem stepIterLin_succ (h m j : ℕ) (f : F[X]) :
    stepIterLin h m f (j + 1) = (stepLin h m j f).comp (stepIterLin h m f j) := rfl

theorem stepIterLin_eq (h m : ℕ) (f : F[X]) (j : ℕ) (x : F[X] × F[X]) :
    stepIterLin h m f j x = stepIter h m f j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [stepIterLin_succ, stepIter_succ, LinearMap.comp_apply, stepLin_apply, ih]

/-! ## 块空间系数的剩余类限制 -/

/-- 块空间元素的非零系数只出现在块内：若 `p.coeff e ≠ 0`，则 `e % q ≤ b`。 -/
theorem blockSpace_coeff_mod {N b : ℕ} {p : F[X]}
    (hp : p ∈ blockSpace (F := F) (Fintype.card F) N b) {e : ℕ}
    (he : p.coeff e ≠ 0) : e % Fintype.card F ≤ b := by
  by_cases hbq : b < Fintype.card F
  · unfold blockSpace at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨⟨i, j⟩, rfl⟩
        have he' : (Finsupp.single (Fintype.card F * i.val + j.val) (1 : F)) e ≠ 0 := by
          simpa [blockMon, Polynomial.coeff_monomial] using he
        by_cases h : e = Fintype.card F * i.val + j.val
        · have hres : e % Fintype.card F = j.val := by
            rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
          rw [hres]
          have := j.isLt
          omega
        · rw [Finsupp.single_eq_of_ne h] at he'
          exact (he' rfl).elim
    | zero => simp at he
    | add x y _ _ ihx ihy =>
        rw [Polynomial.coeff_add] at he
        by_cases hx : x.coeff e = 0
        · rw [hx, zero_add] at he
          exact ihy he
        · exact ihx hx
    | smul a x _ ih =>
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at he
        exact ih (fun h => he (by rw [h, mul_zero]))
  · have hqpos : 0 < Fintype.card F := Fintype.card_pos
    exact (Nat.mod_lt e hqpos).le.trans (by omega)

/-! ## 取余线性映射 -/

/-- 模首一多项式取余作为线性映射。 -/
noncomputable def modLM (M : F[X]) (hM : M.Monic) : F[X] →ₗ[F] F[X] where
  toFun p := p %ₘ M
  map_add' p q := modByMonic_add_eq hM
  map_smul' a p := modByMonic_smul_eq hM a p

/-! ## 消失条件泛函 -/

/-- 第 `j` 个消失条件的多项式值：`(U, V) ↦ V_j(U,V) mod (X^q - X)`。 -/
noncomputable def vanishFun {N b m h j : ℕ} (f : F[X])
    (hM : (X ^ Fintype.card F - X : F[X]).Monic) :
    (blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b) →ₗ[F] F[X] :=
  (modLM (X ^ Fintype.card F - X) hM).comp
    ((LinearMap.snd (R := F) (M := F[X]) (M₂ := F[X])).comp
      ((stepIterLin h m f j).comp
        (LinearMap.prodMap (Submodule.subtype _) (Submodule.subtype _))))

theorem vanishFun_apply {N b m h j : ℕ} (f : F[X])
    (hM : (X ^ Fintype.card F - X : F[X]).Monic)
    (x : blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b) :
    vanishFun (F := F) (N := N) (b := b) (m := m) (h := h) (j := j) f hM x
      = (stepIter h m f j (x.1, x.2)).2 %ₘ (X ^ Fintype.card F - X) := by
  simp [vanishFun, stepIterLin_eq, modLM]

/-- 每个消失分量落在次数 `< N + b + 2j + 1` 的子空间中。 -/
theorem vanishFun_mem_degreeLT {N b m h j : ℕ} (hh : 0 < h) (hb : 1 ≤ b)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hbq : b + 2 * m + 2 < Fintype.card F) (hq1 : 1 < Fintype.card F)
    (hNb : N + b + 2 * m < Fintype.card F)
    (hj : j ≤ m) (hM : (X ^ Fintype.card F - X : F[X]).Monic)
    (x : blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b) :
    vanishFun (F := F) (N := N) (b := b) (m := m) (h := h) (j := j) f hM x ∈
      Polynomial.degreeLT F (N + b + 2 * j + 1) := by
  obtain ⟨U, V⟩ := x
  have hU : (U : F[X]) ∈ blockSpace (F := F) (Fintype.card F) N b := U.2
  have hV : (V : F[X]) ∈ blockSpace (F := F) (Fintype.card F) N b := V.2
  have hinv := stepPair_mem_blockSpace (F := F) hh hb hfdeg hbq hU hV hj
  have hstep : (stepIter h m f j (U, V)).2 ∈
      blockSpace (F := F) (Fintype.card F) N (b + 2 * j) := hinv.2
  have hmod := blockSpace_mod_natDegree_le (F := F) (q := Fintype.card F)
    (N := N) (b := b + 2 * j) hq1 (by omega) hstep
  rw [vanishFun_apply, Polynomial.mem_degreeLT]
  rcases eq_or_ne ((stepIter h m f j (U, V)).2 %ₘ (X ^ Fintype.card F - X)) 0 with h0 | hne
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [← Polynomial.natDegree_lt_iff_degree_lt hne]
    omega

/-- 线性系统：所有 `m` 个消失条件打包为线性映射。 -/
noncomputable def systemMap {N b m h : ℕ} (hh : 0 < h) (hb : 1 ≤ b)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hbq : b + 2 * m + 2 < Fintype.card F) (hq1 : 1 < Fintype.card F)
    (hNb : N + b + 2 * m < Fintype.card F)
    (hM : (X ^ Fintype.card F - X : F[X]).Monic) :
    (blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b) →ₗ[F]
      ((j : Fin m) → Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) :=
  LinearMap.pi (fun j : Fin m =>
    (vanishFun (F := F) (N := N) (b := b) (m := m) (h := h) (j := (j : ℕ)) f hM).codRestrict
      (Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1))
      (fun x => vanishFun_mem_degreeLT (F := F) hh hb hfdeg hbq hq1 hNb
        (Nat.le_of_lt j.isLt) hM x))

/-! ## 维数计算 -/

/-- `degreeLT F n` 的维数是 `n`。 -/
lemma finrank_degreeLT_eq (n : ℕ) :
    Module.finrank F (Polynomial.degreeLT F n) = n := by
  rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F n), Module.finrank_pi]
  simp

/-- 线性系统目标空间的维数：条件数 `Σ_j (N + b + 2j + 1)`。 -/
lemma finrank_system_codomain {N b m : ℕ} :
    Module.finrank F ((j : Fin m) → Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1))
      = ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1) := by
  haveI : ∀ j : Fin m, Module.Free F (Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) :=
    fun j => Module.Free.of_basis (Polynomial.degreeLT.basis F _)
  haveI : ∀ j : Fin m, Module.Finite F (Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) :=
    fun j => Module.Finite.of_basis (Polynomial.degreeLT.basis F _)
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun j _ => finrank_degreeLT_eq _)

/-- 未知数维度：`2 (N+1)(b+1)`。 -/
lemma finrank_system_domain {N b : ℕ} (hb : b < Fintype.card F) :
    Module.finrank F (blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b)
      = 2 * ((N + 1) * (b + 1)) := by
  haveI : Module.Finite F (blockSpace (F := F) (Fintype.card F) N b) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  rw [Module.finrank_prod, finrank_blockSpace (F := F) (N := N) hb]
  ring

/-! ## 非零解存在性 -/

/-- **维数对消**：未知数严格多于条件数时，线性系统有非零解。 -/
theorem exists_vanish_solution {N b m h : ℕ} (hh : 0 < h) (hb : 1 ≤ b)
    (hbq : b + 2 * m + 2 < Fintype.card F) (hq1 : 1 < Fintype.card F)
    (hNb : N + b + 2 * m < Fintype.card F)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hM : (X ^ Fintype.card F - X : F[X]).Monic)
    (hDim : ∑ j : Fin m, (N + b + 2 * (j : ℕ) + 1) < 2 * ((N + 1) * (b + 1))) :
    ∃ x : blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b,
      x ≠ 0 ∧ systemMap (F := F) hh hb hfdeg hbq hq1 hNb hM x = 0 := by
  haveI : FiniteDimensional F (blockSpace (F := F) (Fintype.card F) N b) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  haveI : ∀ j : Fin m, Module.Finite F (Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) :=
    fun j => Module.Finite.of_basis (Polynomial.degreeLT.basis F _)
  haveI : FiniteDimensional F ((j : Fin m) →
      Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) := inferInstance
  have hcod : Module.finrank F ((j : Fin m) →
      Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1))
      < Module.finrank F (blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b) := by
    rw [finrank_system_codomain, finrank_system_domain (F := F) (N := N) (by omega)]
    exact hDim
  have hker := LinearMap.ker_ne_bot_of_finrank_lt
    (f := systemMap (F := F) hh hb hfdeg hbq hq1 hNb hM) hcod
  obtain ⟨x, hxker, hxne⟩ := (Submodule.ne_bot_iff _).mp hker
  exact ⟨x, hxne, hxker⟩

/-- 非零解的每个 `V_j` 都在 `F` 的全部点上消失（模 `X^q - X` 为 0）。 -/
theorem vanish_condition_of_solution {N b m h : ℕ} (hh : 0 < h) (hb : 1 ≤ b)
    (hbq : b + 2 * m + 2 < Fintype.card F) (hq1 : 1 < Fintype.card F)
    (hNb : N + b + 2 * m < Fintype.card F)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hM : (X ^ Fintype.card F - X : F[X]).Monic)
    (x : blockSpace (F := F) (Fintype.card F) N b ×
        blockSpace (F := F) (Fintype.card F) N b)
    (hx : systemMap (F := F) hh hb hfdeg hbq hq1 hNb hM x = 0) (j : Fin m) :
    (stepIter h m f (j : ℕ) (x.1, x.2)).2 %ₘ (X ^ Fintype.card F - X) = 0 := by
  have h1 := congrArg (fun t => ((t j : Polynomial.degreeLT F (N + b + 2 * (j : ℕ) + 1)) :
    F[X])) hx
  simp only [systemMap, LinearMap.pi_apply, LinearMap.codRestrict_apply,
    ZeroMemClass.coe_zero] at h1
  rwa [vanishFun_apply] at h1

/-- 序列第 `j` 步分量的次数上界 `q N + b + 2j`。 -/
theorem stepIter_natDegree_le {N b m h j : ℕ} (hh : 0 < h) (hb : 1 ≤ b)
    {f : F[X]} (hfdeg : f.natDegree = 3)
    (hbq : b + 2 * m + 2 < Fintype.card F)
    {U V : F[X]}
    (hU : U ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hV : V ∈ blockSpace (F := F) (Fintype.card F) N b)
    (hj : j ≤ m) :
    (stepIter h m f j (U, V)).1.natDegree ≤ Fintype.card F * N + b + 2 * j ∧
      (stepIter h m f j (U, V)).2.natDegree ≤ Fintype.card F * N + b + 2 * j := by
  have hinv := stepPair_mem_blockSpace (F := F) hh hb hfdeg hbq hU hV hj
  constructor
  · have := blockSpace_natDegree_le (F := F) (q := Fintype.card F) (N := N)
      (b := b + 2 * j) hinv.1
    omega
  · have := blockSpace_natDegree_le (F := F) (q := Fintype.card F) (N := N)
      (b := b + 2 * j) hinv.2
    omega

end FormalDerivativeRiemann
