import FormalDerivativeRiemann.KummerPointBridge

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂情形的结构引理（逻辑块 S1）

设 `D = ∏_{a ∈ s} (X − a)`（`s` 是 `k` 中互不相同的根，`r = |s|`）。本块给出

* `resultant_prod_X_sub_C`：首一 `f` 满足
  `Res(f, D) = (−1)^{deg f · r} ∏_{a∈s} f(a)`；
* `kummerChar_resultant_prod`：扭特征读数分解为
  `φ(Res) = φ((−1)^{deg f·r}) · ∏_{a∈s} φ(f(a))`。

下一块把 `Σ_{首一 f, deg n} ∏_a φ(f(a))` 用除法分解为
`q^{n−r}·∏_a (Σ_x φ(x))`（`n ≥ r`），从而 `A_n = 0`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **结式按线性因子展开**：
`Res(f, ∏_{a∈s}(X−a)) = (−1)^{deg f·|s|} · ∏_{a∈s} f(a)`。 -/
theorem resultant_prod_X_sub_C {s : Finset k} {f : k[X]} (hf : f.Monic) :
    f.resultant (∏ a ∈ s, (Polynomial.X - Polynomial.C a))
      = (-1) ^ (f.natDegree * s.card) * ∏ a ∈ s, f.eval a := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Polynomial.resultant_prod_right (∅ : Finset k) f
      (fun a => Polynomial.X - Polynomial.C a) f.natDegree le_rfl (by simp)]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hXa : (Polynomial.X - Polynomial.C a : k[X]) ≠ 0 :=
      (Polynomial.monic_X_sub_C a).ne_zero
    have hP0 : (∏ b ∈ s, (Polynomial.X - Polynomial.C b) : k[X]) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro b _
      exact (Polynomial.monic_X_sub_C b).ne_zero
    rw [natDegree_mul hXa hP0,
      Polynomial.resultant_mul_right f (Polynomial.X - Polynomial.C a)
        (∏ b ∈ s, (Polynomial.X - Polynomial.C b)) f.natDegree le_rfl,
      Polynomial.natDegree_X_sub_C,
      Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := a) le_rfl,
      ih,
      Finset.prod_insert ha]
    have hsign : (-1 : k) ^ f.natDegree * (-1 : k) ^ (f.natDegree * s.card)
        = (-1 : k) ^ (f.natDegree * (s.card + 1)) := by
      rw [← pow_add, Nat.mul_succ]
      congr 1
      omega
    calc (-1 : k) ^ f.natDegree * f.eval a
          * ((-1 : k) ^ (f.natDegree * s.card) * ∏ b ∈ s, f.eval b)
        = ((-1 : k) ^ f.natDegree * (-1 : k) ^ (f.natDegree * s.card))
            * (f.eval a * ∏ b ∈ s, f.eval b) := by ring
      _ = (-1 : k) ^ (f.natDegree * (s.card + 1))
            * (f.eval a * ∏ b ∈ s, f.eval b) := by rw [hsign]

/-- **扭特征读数的结式分解**。 -/
theorem kummerChar_resultant_prod {s : Finset k} (φ : MulChar kˣ ℂ)
    {D : k[X]} (hD : D = ∏ a ∈ s, (Polynomial.X - Polynomial.C a))
    {f : k[X]} (hf : f.Monic) :
    kummerChar φ (f.resultant D)
      = kummerChar φ ((-1) ^ (f.natDegree * s.card)) * ∏ a ∈ s, kummerChar φ (f.eval a) := by
  classical
  rw [hD, resultant_prod_X_sub_C hf, map_mul, map_pow, map_prod]

/-! ## 单点平移与消失（S2） -/

/-- 平移 `f ↦ f + C c · q`（`deg q < n`）保持首一 `n` 次。 -/
theorem monicFinsetQ_add_C_mul {n : ℕ} (hn : 1 ≤ n) (c : k) {q : k[X]} (hq : q.natDegree < n)
    {g : k[X]} (hg : g ∈ monicFinsetQ (k := k) n) :
    g + C c * q ∈ monicFinsetQ (k := k) n := by
  classical
  obtain ⟨hgm, hgd⟩ := mem_monicFinsetQ.mp hg
  refine mem_monicFinsetQ.mpr ⟨?_, ?_⟩
  · refine Monic.add_of_left hgm ?_
    have hdeg : degree (C c * q : k[X]) ≤ (q.natDegree : WithBot ℕ) := by
      calc degree (C c * q : k[X]) ≤ degree (C c) + degree q :=
            Polynomial.degree_mul_le (Polynomial.C c) q
        _ ≤ (0 : WithBot ℕ) + (q.natDegree : WithBot ℕ) :=
            add_le_add degree_C_le degree_le_natDegree
        _ = (q.natDegree : WithBot ℕ) := zero_add _
    calc degree (C c * q : k[X]) ≤ (q.natDegree : WithBot ℕ) := hdeg
      _ < ((n : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hq
      _ = degree g := by rw [degree_eq_natDegree hgm.ne_zero, hgd]
  · have hlt : (C c * q : k[X]).natDegree < g.natDegree := by
      rw [hgd]
      have h1 : (C c * q : k[X]).natDegree ≤ (C c).natDegree + q.natDegree := natDegree_mul_le
      rw [Polynomial.natDegree_C, zero_add] at h1
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hgd]

/-- **单点平移的乘积和消失**：`s` 非空、`φ ≠ 1`、`n ≥ |s|` 时
`Σ_{首一 f, deg n} ∏_{a∈s} φ(f(a)) = 0`。 -/
theorem sum_prod_eval_eq_zero {s : Finset k} (hs : s.Nonempty) (φ : MulChar kˣ ℂ)
    (hφ : φ ≠ 1) {n : ℕ} (hn : s.card ≤ n) :
    (∑ f ∈ monicFinsetQ (k := k) n, ∏ a ∈ s, kummerChar φ (f.eval a)) = 0 := by
  classical
  have hkne : (kummerChar φ : MulChar k ℂ) ≠ 1 := by
    intro h
    apply hφ
    apply MulChar.ext'
    intro a
    have h2 := DFunLike.congr_fun h (a : k)
    rw [MulChar.one_apply (R := k) (R' := ℂ) (x := (a : k)) ⟨a, rfl⟩,
      kummerChar_apply_unit] at h2
    rw [h2, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := a)
      (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)]
  have hn1 : 1 ≤ n := le_trans (Finset.card_pos.mpr hs) hn
  obtain ⟨a₀, ha₀⟩ := hs
  -- `q`：在 `s.erase a₀` 上取零、在 `a₀` 处非零
  set q : k[X] := ∏ a ∈ s.erase a₀, (Polynomial.X - Polynomial.C a) with hqdef
  have hq_deg : q.natDegree = (s.erase a₀).card := by
    rw [hqdef, natDegree_prod _ _ (fun a _ => (monic_X_sub_C a).ne_zero)]
    simp
  have hq_lt : q.natDegree < n := by
    rw [hq_deg, Finset.card_erase_of_mem ha₀]
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
    omega
  have hq_van : ∀ a ∈ s.erase a₀, q.eval a = 0 := by
    intro a ha
    rw [hqdef, eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  have hq_a₀ : q.eval a₀ ≠ 0 := by
    rw [hqdef, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun a ha => ?_)
    rw [Finset.mem_erase] at ha
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => ha.1 h.symm
  -- 每个 `c` 的平移保持和不变
  have hS : ∀ c : k,
      (∑ f ∈ monicFinsetQ (k := k) n, ∏ a ∈ s, kummerChar φ (f.eval a))
        = ∑ f ∈ monicFinsetQ (k := k) n,
            ∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a) := by
    intro c
    have hset : (monicFinsetQ (k := k) n).image (fun f => f + C c * q)
        = monicFinsetQ (k := k) n := by
      ext f
      rw [Finset.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact monicFinsetQ_add_C_mul hn1 c hq_lt hg
      · intro hf
        refine ⟨f + C (-c) * q, monicFinsetQ_add_C_mul hn1 (-c) hq_lt hf, ?_⟩
        rw [map_neg]
        ring
    have hinj : ∀ a1 ∈ monicFinsetQ (k := k) n, ∀ a2 ∈ monicFinsetQ (k := k) n,
        a1 + C c * q = a2 + C c * q → a1 = a2 := fun a1 _ a2 _ h => add_right_cancel h
    calc (∑ f ∈ monicFinsetQ (k := k) n, ∏ a ∈ s, kummerChar φ (f.eval a))
        = ∑ f ∈ (monicFinsetQ (k := k) n).image (fun f => f + C c * q),
            ∏ a ∈ s, kummerChar φ (f.eval a) := by rw [hset]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            ∏ a ∈ s, kummerChar φ ((f + C c * q).eval a) := by rw [Finset.sum_image hinj]
      _ = ∑ f ∈ monicFinsetQ (k := k) n,
            ∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          refine Finset.prod_congr rfl (fun a _ => ?_)
          rw [eval_add, eval_mul, eval_C]
  -- 对 `c` 求和，拆出 `a₀` 后用特征正交性
  have hzero : (∑ c : k, ∑ f ∈ monicFinsetQ (k := k) n,
      ∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun f _ => ?_)
    have hsplit : ∀ c : k, (∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a))
        = kummerChar φ (f.eval a₀ + c * q.eval a₀)
          * ∏ a ∈ s.erase a₀, kummerChar φ (f.eval a) := by
      intro c
      have hprod : (∏ a ∈ s.erase a₀, kummerChar φ (f.eval a + c * q.eval a))
          = ∏ a ∈ s.erase a₀, kummerChar φ (f.eval a) := by
        refine Finset.prod_congr rfl (fun a ha => ?_)
        have h0 : q.eval a = 0 := hq_van a ha
        rw [h0, mul_zero, add_zero]
      have hmain : (∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a))
          = (∏ a ∈ s.erase a₀, kummerChar φ (f.eval a + c * q.eval a))
            * kummerChar φ (f.eval a₀ + c * q.eval a₀) :=
        (Finset.prod_erase_mul (s := s) (a := a₀) _ ha₀).symm
      rw [hmain, hprod]
      ring
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), ← Finset.sum_mul]
    have hinner : (∑ c : k, kummerChar φ (f.eval a₀ + c * q.eval a₀)) = 0 := by
      let e : k ≃ k :=
        { toFun := fun c => f.eval a₀ + c * q.eval a₀
          invFun := fun x => (x - f.eval a₀) / q.eval a₀
          left_inv := fun c => by
            show (f.eval a₀ + c * q.eval a₀ - f.eval a₀) / q.eval a₀ = c
            field_simp
            ring
          right_inv := fun x => by
            show f.eval a₀ + (x - f.eval a₀) / q.eval a₀ * q.eval a₀ = x
            field_simp
            ring }
      rw [Fintype.sum_equiv e (fun c => kummerChar φ (f.eval a₀ + c * q.eval a₀))
        (fun x => kummerChar φ x) (fun c => rfl)]
      exact MulChar.sum_eq_zero_of_ne_one hkne
    rw [hinner, zero_mul]
  -- 平均：`q · S = 0`
  have hcard : (∑ c : k, (∑ f ∈ monicFinsetQ (k := k) n,
        ∏ a ∈ s, kummerChar φ (f.eval a + c * q.eval a)))
      = (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
          ∏ a ∈ s, kummerChar φ (f.eval a)) := by
    rw [Finset.sum_congr rfl (fun c _ => (hS c).symm)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul : (Fintype.card k : ℂ) * (∑ f ∈ monicFinsetQ (k := k) n,
        ∏ a ∈ s, kummerChar φ (f.eval a)) = 0 := by
    rw [← hcard]
    exact hzero
  exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- **分裂模的 Euler 系数消失**：`D = ∏_{a∈s}(X−a)`（`s` 非空）、`φ ≠ 1`、
`n ≥ |s|` 时 `A_n = 0`——即扭 L 因子的次数 ≤ `|s| − 1`。 -/
theorem AQ_kummer_split_eq_zero {s : Finset k} (hs : s.Nonempty) (φ : MulChar kˣ ℂ)
    (hφ : φ ≠ 1) {D : k[X]} (hD : D = ∏ a ∈ s, (Polynomial.X - Polynomial.C a))
    {n : ℕ} (hn : s.card ≤ n) :
    AQ (fun f => kummerChar φ (f.resultant D)) n = 0 := by
  classical
  have hstep : ∀ f ∈ monicFinsetQ (k := k) n,
      kummerChar φ (f.resultant D)
        = kummerChar φ ((-1) ^ (n * s.card)) * ∏ a ∈ s, kummerChar φ (f.eval a) := by
    intro f hf
    obtain ⟨hfm, hfd⟩ := mem_monicFinsetQ.mp hf
    rw [kummerChar_resultant_prod φ hD hfm, hfd]
  rw [AQ, Finset.sum_congr rfl hstep, ← Finset.mul_sum,
    sum_prod_eval_eq_zero hs φ hφ hn, mul_zero]

end Kummer
end FormalDerivativeRiemann
