import FormalDerivativeRiemann.HyperellipticBombieri

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次 Bombieri 构造的两条前置引理

偶数次超椭圆模型 `y² = D`（`deg D = 2g+2`）的 Stepanov/Bombieri 构造需要
两件在奇数次的 `HyperellipticBombieri` 中由 `Odd d` 自动成立、偶数次却要单独论证的事：

* `affCount_comp_X_add_C`：仿射点数在平移 `x ↦ x + c` 下不变。
  注意：平移把次高项系数 `a_{d-1}` 改为 `a_{d-1} + d·c`，`p ∣ d` 时
  （如 `deg D = 6` 在 `F₃`）平移无法把次高项归一化为非零，
  旧注释"故可把 `D` 归一化成次高项系数非零"不成立。
  `smonoE` 路线若使用需另找归一化手段；
  偶数层的 Bombieri 界已由 `EvenSubtowerBombieri`（倒数平移归约）无条件给出，
  不依赖此引理的归一化用法。
* `normPoly_eq_zero_of_squarefree`：`D` 平方自由、正次数时 `A² = D·B²` 只有零解。
  奇数次用次数奇偶性一步得到；偶数次必须用平方自由性：`f ∣ A² ⇒ f ∣ A`
  （`Squarefree.dvd_pow_iff_dvd`），再对 `deg A` 做强递降。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **仿射点数在平移下不变**：`affCount (f(X + c)) = affCount f`。 -/
theorem affCount_comp_X_add_C (f : F[X]) (c : F) :
    affCount (f.comp (Polynomial.X + Polynomial.C c)) = affCount f := by
  classical
  unfold affCount
  refine Finset.card_bij (fun pt _ => (pt.1 + c, pt.2)) ?_ ?_ ?_
  · intro pt hpt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpt ⊢
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hpt
    exact hpt
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (add_right_cancel hpq.1) hpq.2
  · intro q hq
    refine ⟨(q.1 - c, q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        sub_add_cancel]
      exact hq
    · simp

/-- **平方自由模的范数零点**：`f` 平方自由且正次数时，`A² = f·B²` 推出 `A = 0 ∧ B = 0`。

奇数次情形由 `Odd d` 的次数奇偶性给出（`HyperellipticDegree.normPoly_eq_zero_iff_gen`）；
偶数次用平方自由性递降：`f ∣ A² ⇒ f ∣ A`，约去 `f` 后 `deg A` 严格下降。 -/
theorem normPoly_eq_zero_of_squarefree {f : F[X]} {d : ℕ} (hdeg : f.natDegree = d)
    (hd : 0 < d) (hsf : Squarefree f) {u : CFunc f} (h : CFunc.normPoly u = 0) :
    u.A = 0 ∧ u.B = 0 := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    omega
  have htwo : (2 : ℕ) ≠ 0 := by norm_num
  have hAB : u.A ^ 2 = f * u.B ^ 2 := sub_eq_zero.mp h
  have H : ∀ N, ∀ A B : F[X], A.natDegree ≤ N → A ^ 2 = f * B ^ 2 → A = 0 ∧ B = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      intro A B hdegA hAB'
      rcases eq_or_ne A 0 with hA | hA
      · subst hA
        rw [zero_pow htwo] at hAB'
        refine ⟨rfl, ?_⟩
        rcases mul_eq_zero.mp hAB'.symm with h1 | h1
        · exact absurd h1 hf0
        · exact (pow_eq_zero_iff htwo).mp h1
      · exfalso
        -- `f ∣ A²` ⇒ `f ∣ A`
        have hdiv2 : f ∣ A ^ 2 := ⟨B ^ 2, hAB'⟩
        have hdivA : f ∣ A := (hsf.dvd_pow_iff_dvd htwo).mp hdiv2
        obtain ⟨A₁, hA₁⟩ := hdivA
        have hA₁ne : A₁ ≠ 0 := by
          rintro rfl
          exact hA (by rw [hA₁, mul_zero])
        -- 约去一个 `f`
        have hkey : f * A₁ ^ 2 = B ^ 2 := by
          refine mul_left_cancel₀ hf0 ?_
          calc f * (f * A₁ ^ 2) = (f * A₁) ^ 2 := by ring
            _ = f * B ^ 2 := by rw [← hA₁]; exact hAB'
        have hdivB : f ∣ B :=
          (hsf.dvd_pow_iff_dvd htwo).mp ⟨A₁ ^ 2, hkey.symm⟩
        obtain ⟨B₁, hB₁⟩ := hdivB
        have hsolve : A₁ ^ 2 = f * B₁ ^ 2 := by
          refine mul_left_cancel₀ hf0 ?_
          calc f * A₁ ^ 2 = B ^ 2 := hkey
            _ = (f * B₁) ^ 2 := by rw [hB₁]
            _ = f * (f * B₁ ^ 2) := by ring
        -- 次数严格下降
        have hlt : A₁.natDegree < N := by
          have h1 : (f * A₁).natDegree = d + A₁.natDegree := by
            rw [Polynomial.natDegree_mul hf0 hA₁ne, hdeg]
          have h2 : A.natDegree = d + A₁.natDegree := by rw [hA₁, h1]
          omega
        exact hA₁ne (IH A₁.natDegree hlt A₁ B₁ le_rfl hsolve).1
  exact H u.A.natDegree u.A u.B le_rfl hAB

end FormalDerivativeRiemann
