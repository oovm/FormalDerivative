import FormalDerivativeRiemann.KummerThreePoint
import FormalDerivativeRiemann.KummerFermatBound
import FormalDerivativeRiemann.GaussJacobiModulus
import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般三点指数 `y^m = x^a (x−1)^b`（逻辑块 K4a）

把 K1 的机制从 `(a,b) = (1,1)` 推广到任意 `a,b ≥ 1`：

* `resultant_x_pow_mul_x_sub_one_pow`：
  首一 `f` 满足 `Res(f, X^a(X−1)^b) = (−1)^{deg f·(a+b)}·f(0)^a·f(1)^b`；
* `kummerRes_x_pow`：扭特征读数 `φ(Res) = φ(−1)^{m(a+b)}·φ(f(0))^a·φ(f(1))^b`；
* `AQ_x_pow_eq_zero`：`m ∤ b`（`φ^b ≠ 1`）时 `A_n = 0`（`n ≥ 2`），
  仍由 `X^{n−1}` 系数平移 + 特征正交性；
* `AQ_one_x_pow_eq`：`A_1 = φ(−1)^b·J(φ^a, φ^b)`（Jacobi 和读数）。

配套 `|J(φ^a,φ^b)| = √q` 需要 `gcd(m, a b (a+b)) = 1`，见后续块。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 结式：`X^a (X−1)^b` -/

/-- `Res(f, X^a) = ((−1)^{deg f} f(0))^a`。 -/
theorem resultant_X_pow (f : k[X]) (hf : f.Monic) (a : ℕ) :
    f.resultant ((Polynomial.X : k[X]) ^ a)
      = (((-1 : k) ^ f.natDegree) * f.eval 0) ^ a := by
  classical
  have hXa : (Polynomial.X : k[X]) ^ a = ∏ _i ∈ Finset.range a, (Polynomial.X : k[X]) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hXa, resultant_prod_right (Finset.range a) f (fun _ => (Polynomial.X : k[X]))
    f.natDegree le_rfl (by simp)]
  have hfac : ∀ i ∈ Finset.range a, f.resultant (Polynomial.X : k[X]) f.natDegree
      = ((-1 : k) ^ f.natDegree) * f.eval 0 := by
    intro i _
    rw [show (Polynomial.X : k[X]) = Polynomial.X - Polynomial.C 0 from by simp,
      Polynomial.natDegree_X_sub_C]
    exact Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 0) le_rfl
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- `Res(f, (X−1)^b) = ((−1)^{deg f} f(1))^b`。 -/
theorem resultant_X_sub_one_pow (f : k[X]) (hf : f.Monic) (b : ℕ) :
    f.resultant ((Polynomial.X - 1 : k[X]) ^ b)
      = (((-1 : k) ^ f.natDegree) * f.eval 1) ^ b := by
  classical
  have hXb : (Polynomial.X - 1 : k[X]) ^ b
      = ∏ _i ∈ Finset.range b, (Polynomial.X - 1 : k[X]) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hXb, resultant_prod_right (Finset.range b) f
    (fun _ => (Polynomial.X - 1 : k[X])) f.natDegree le_rfl ?_]
  swap
  · rw [Finset.prod_const, Finset.card_range]
    have hlc : (Polynomial.X - 1 : k[X]).leadingCoeff = 1 := by
      rw [show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp]
      exact Polynomial.monic_X_sub_C 1
    rw [hlc, one_pow]
    exact one_ne_zero
  have hfac : ∀ i ∈ Finset.range b, f.resultant (Polynomial.X - 1 : k[X]) f.natDegree
      = ((-1 : k) ^ f.natDegree) * f.eval 1 := by
    intro i _
    rw [show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 from by simp,
      Polynomial.natDegree_X_sub_C]
    exact Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 1) le_rfl
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- **一般三点模的结式**：`Res(f, X^a(X−1)^b) = (−1)^{deg f·(a+b)} f(0)^a f(1)^b`。 -/
theorem resultant_x_pow_mul_x_sub_one_pow (f : k[X]) (hf : f.Monic) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    f.resultant ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)
      = (-1) ^ (f.natDegree * (a + b)) * (f.eval 0) ^ a * (f.eval 1) ^ b := by
  classical
  have hXane : (Polynomial.X : k[X]) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have hXbne : ((Polynomial.X - 1 : k[X])) ^ b ≠ 0 := by
    have h : (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [h]
    exact pow_ne_zero b (Polynomial.monic_X_sub_C 1).ne_zero
  have hdeg : ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b).natDegree = a + b := by
    rw [natDegree_mul hXane hXbne, Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hdeg]
  have hn : (a + b) = ((Polynomial.X : k[X]) ^ a).natDegree
      + (((Polynomial.X - 1) : k[X]) ^ b).natDegree := by
    rw [Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hn, Polynomial.resultant_mul_right f ((Polynomial.X : k[X]) ^ a)
    ((Polynomial.X - 1) ^ b) f.natDegree le_rfl]
  rw [resultant_X_pow f hf a, resultant_X_sub_one_pow f hf b]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hpow : ((-1 : k) ^ (f.natDegree * a)) * ((-1 : k) ^ (f.natDegree * b))
      = (-1 : k) ^ (f.natDegree * (((Polynomial.X : k[X]) ^ a).natDegree
          + (((Polynomial.X - 1) : k[X]) ^ b).natDegree)) := by
    rw [← pow_add, ← Nat.mul_add, Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  calc ((-1 : k) ^ (f.natDegree * a) * f.eval 0 ^ a)
        * ((-1 : k) ^ (f.natDegree * b) * f.eval 1 ^ b)
      = (((-1 : k) ^ (f.natDegree * a)) * ((-1 : k) ^ (f.natDegree * b)))
          * (f.eval 0 ^ a * f.eval 1 ^ b) := by ring
    _ = (-1 : k) ^ (f.natDegree * (((Polynomial.X : k[X]) ^ a).natDegree
          + (((Polynomial.X - 1) : k[X]) ^ b).natDegree))
          * f.eval 0 ^ a * f.eval 1 ^ b := by rw [hpow]; ring

/-- 扭特征的一般三点读数。 -/
theorem kummerRes_x_pow (φ : MulChar kˣ ℂ) {f : k[X]} (hf : f.Monic) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) f
      = kummerChar φ ((-1) ^ (f.natDegree * (a + b)))
        * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b := by
  unfold kummerRes
  rw [resultant_x_pow_mul_x_sub_one_pow f hf ha hb]
  simp only [map_mul, map_pow]

/-! ## 一般 `(a,b)` 的 `A_n` 消失与 `A_1` -/

/-- 零延拓保持幂非平凡。 -/
theorem kummerChar_pow_ne_one {c : ℕ} (hc : 0 < c) {φ : MulChar kˣ ℂ}
    (h : φ ^ c ≠ 1) : ((kummerChar φ : MulChar k ℂ)) ^ c ≠ 1 := by
  intro hχ
  apply h
  apply MulChar.ext'
  intro a
  have hval : (((kummerChar φ : MulChar k ℂ)) ^ c) (a : k)
      = (1 : MulChar k ℂ) (a : k) := congrArg (fun χ : MulChar k ℂ => χ (a : k)) hχ
  rw [MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hc), kummerChar_apply_unit,
    MulChar.one_apply (R := k) (R' := ℂ) (x := (a : k)) ⟨a, rfl⟩,
    ← MulChar.pow_apply' φ (Nat.pos_iff_ne_zero.mp hc) a] at hval
  rw [hval, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := a)
    (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)]

/-- 与 `m` 互素的指数使 `φ^c ≠ 1`。 -/
theorem pow_ne_one_of_coprime (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1) (hφm : φ ^ m = 1)
    {c : ℕ} (hc : Nat.Coprime m c) : φ ^ c ≠ 1 := by
  intro h
  have hdvd : orderOf φ ∣ c := orderOf_dvd_iff_pow_eq_one.mpr h
  have hdvdm : orderOf φ ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hφm
  have hg : orderOf φ ∣ Nat.gcd m c := Nat.dvd_gcd hdvdm hdvd
  rw [show Nat.gcd m c = 1 from hc] at hg
  exact hφ (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg))

/-- **一般指数的 Euler 系数消失**：`φ^b ≠ 1` 时 `A_n = 0`（`n ≥ 2`）。 -/
theorem AQ_x_pow_eq_zero (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hbsq : ((kummerChar φ : MulChar k ℂ)) ^ b ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    AQ (kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) n = 0 := by
  classical
  have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
  have hAQ : AQ (kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) n
      = ∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ ((-1) ^ (n * (a + b)))
            * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b := by
    rw [AQ]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    obtain ⟨hfm, hfd⟩ := mem_monicFinsetQ.mp hf
    rw [kummerRes_x_pow φ hfm ha hb, hfd]
  rw [hAQ]
  have hshift : ∀ c : k,
      (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ ((-1) ^ (n * (a + b)))
            * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1 - c)) ^ b)
        = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ ((-1) ^ (n * (a + b)))
              * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b := by
    intro c
    have hset : (monicFinsetQ (k := k) n).image (fun f => f + C c * X ^ (n - 1))
        = monicFinsetQ (k := k) n := by
      ext f
      rw [Finset.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact monicFinsetQ_add_low (by omega) c hg
      · intro hf
        refine ⟨f + C (-c) * X ^ (n - 1), monicFinsetQ_add_low (by omega) (-c) hf, ?_⟩
        rw [map_neg]
        ring
    have hinj : ∀ a₁ ∈ monicFinsetQ (k := k) n, ∀ b₁ ∈ monicFinsetQ (k := k) n,
        a₁ + C c * X ^ (n - 1) = b₁ + C c * X ^ (n - 1) → a₁ = b₁ :=
      fun a₁ _ b₁ _ h => add_right_cancel h
    calc (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ ((-1) ^ (n * (a + b)))
            * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1 - c)) ^ b)
        = ∑ f ∈ (monicFinsetQ (k := k) n).image (fun f => f + C c * X ^ (n - 1)),
            kummerChar φ ((-1) ^ (n * (a + b)))
              * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1 - c)) ^ b := by
            rw [hset]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ ((-1) ^ (n * (a + b)))
              * (kummerChar φ ((f + C c * X ^ (n - 1)).eval 0)) ^ a
              * (kummerChar φ ((f + C c * X ^ (n - 1)).eval 1 - c)) ^ b := by
            rw [Finset.sum_image hinj]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ ((-1) ^ (n * (a + b)))
              * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have h0 : 0 < n - 1 := by omega
            have hz0 : (f + C c * X ^ (n - 1)).eval 0 = f.eval 0 := by
              simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
              rw [zero_pow h0.ne', mul_zero, add_zero]
            have hz1 : (f + C c * X ^ (n - 1)).eval 1 = f.eval 1 + c := by
              simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one]
            rw [hz0, hz1, add_sub_cancel_right]
  have h1 : (∑ c : k, ∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ ((-1) ^ (n * (a + b)))
          * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1 - c)) ^ b)
      = (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
          kummerChar φ ((-1) ^ (n * (a + b)))
            * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b) := by
    rw [Finset.sum_congr rfl (fun c _ => hshift c)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (∑ c : k, ∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ ((-1) ^ (n * (a + b)))
          * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1 - c)) ^ b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun f _ => ?_)
    rw [← Finset.mul_sum]
    have hsum : (∑ c : k, (kummerChar φ (f.eval 1 - c)) ^ b) = 0 := by
      rw [Fintype.sum_equiv (Equiv.subLeft (f.eval 1))
        (fun c : k => (kummerChar φ (f.eval 1 - c)) ^ b)
        (fun y : k => (kummerChar φ y) ^ b) (fun c => rfl)]
      rw [Finset.sum_congr rfl (fun y _ =>
        (MulChar.pow_apply' (kummerChar φ) hb0 y).symm)]
      exact MulChar.sum_eq_zero_of_ne_one hbsq
    rw [hsum, mul_zero]
  have hzero : (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
        kummerChar φ ((-1) ^ (n * (a + b)))
          * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b) = 0 := by
    rw [← h1, h2]
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- **一般指数的 `A_1`**：`A_1 = φ((−1)^{a+b})·φ(−1)^a·J(φ^a, φ^b)`。 -/
theorem AQ_one_x_pow_eq (φ : MulChar kˣ ℂ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    AQ (kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) 1
      = kummerChar φ ((-1) ^ (a + b)) * (kummerChar φ (-1)) ^ a
        * jacobiSum (((kummerChar φ : MulChar k ℂ)) ^ a)
            (((kummerChar φ : MulChar k ℂ)) ^ b) := by
  classical
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
  have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 1 h)]
  have hterm : ∀ a' : Fin 1 → k,
      kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) (monicOfG 1 a')
        = kummerChar φ ((-1) ^ (a + b)) * (kummerChar φ (a' 0)) ^ a
            * (kummerChar φ (1 + a' 0)) ^ b := by
    intro a'
    rw [kummerRes_x_pow φ (monic_monicOfG 1 a') ha hb]
    have h0 : (monicOfG 1 a').eval 0 = a' 0 := by simp [monicOfG]
    have h1 : (monicOfG 1 a').eval 1 = 1 + a' 0 := by simp [monicOfG]
    rw [h0, h1, show (monicOfG 1 a').natDegree = 1 from natDegree_monicOfG 1 a', one_mul]
  rw [Finset.sum_congr rfl (fun a' _ => hterm a')]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) k)
    (fun a' : Fin 1 → k => kummerChar φ ((-1) ^ (a + b)) * (kummerChar φ (a' 0)) ^ a
      * (kummerChar φ (1 + a' 0)) ^ b)
    (fun c : k => kummerChar φ ((-1) ^ (a + b)) * (kummerChar φ c) ^ a
      * (kummerChar φ (1 + c)) ^ b) (fun a' => rfl)]
  rw [show (∑ c : k, kummerChar φ ((-1) ^ (a + b)) * (kummerChar φ c) ^ a
        * (kummerChar φ (1 + c)) ^ b)
      = kummerChar φ ((-1) ^ (a + b))
        * ∑ c : k, (kummerChar φ c) ^ a * (kummerChar φ (1 + c)) ^ b from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)]
  have hneg : (∑ c : k, (kummerChar φ c) ^ a * (kummerChar φ (1 + c)) ^ b)
      = (kummerChar φ (-1)) ^ a
        * ∑ x : k, (kummerChar φ x) ^ a * (kummerChar φ (1 - x)) ^ b := by
    rw [Fintype.sum_equiv (Equiv.neg k)
      (fun c : k => (kummerChar φ c) ^ a * (kummerChar φ (1 + c)) ^ b)
      (fun x : k => (kummerChar φ (-x)) ^ a * (kummerChar φ (1 + (-x))) ^ b)
      (fun c => by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [show (1 : k) + (-x) = 1 - x by ring, show (-x : k) = -1 * x by ring]
    rw [map_mul, mul_pow]
    ring
  rw [hneg]
  have hJ : (∑ x : k, (kummerChar φ x) ^ a * (kummerChar φ (1 - x)) ^ b)
      = jacobiSum (((kummerChar φ : MulChar k ℂ)) ^ a)
          (((kummerChar φ : MulChar k ℂ)) ^ b) := by
    rw [jacobiSum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [MulChar.pow_apply' _ ha0, MulChar.pow_apply' _ hb0]
  rw [hJ]
  ring

/-- **一般指数的 `A_1` 模长**：`‖A_1‖ = √q`（`gcd(m, a b (a+b)) = 1`）。 -/
theorem norm_AQ_one_x_pow (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1) (hφm : φ ^ m = 1)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime m a) (hcb : Nat.Coprime m b) (hcab : Nat.Coprime m (a + b)) :
    ‖AQ (kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) 1‖
      = Real.sqrt (Fintype.card k) := by
  classical
  obtain ⟨θ, hθ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  have hχa : ((kummerChar φ : MulChar k ℂ)) ^ a ≠ 1 :=
    kummerChar_pow_ne_one ha (pow_ne_one_of_coprime φ hφ hφm hca)
  have hχb : ((kummerChar φ : MulChar k ℂ)) ^ b ≠ 1 :=
    kummerChar_pow_ne_one hb (pow_ne_one_of_coprime φ hφ hφm hcb)
  have hχab : ((kummerChar φ : MulChar k ℂ)) ^ a
      * ((kummerChar φ : MulChar k ℂ)) ^ b ≠ 1 := by
    rw [← pow_add]
    exact kummerChar_pow_ne_one (by omega) (pow_ne_one_of_coprime φ hφ hφm hcab)
  rw [AQ_one_x_pow_eq φ ha hb, norm_mul, norm_mul, norm_pow,
    PowerFiber.norm_apply_eq_one (χ := kummerChar φ) (a := (-1 : k)) (by norm_num),
    PowerFiber.norm_apply_eq_one (χ := kummerChar φ) (a := (-1) ^ (a + b)) (by simp),
    norm_jacobiSum _ _ hχa hχb hχab θ hθ]
  simp

end Kummer
end FormalDerivativeRiemann
