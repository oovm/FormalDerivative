import FormalDerivativeRiemann.GeneralCubicMixed
import FormalDerivativeRiemann.GeneralCubicL
import FormalDerivativeRiemann.F5Exact
import FormalDerivativeRiemann.OddCharA2
import FormalDerivativeRiemann.OddCharPointCount

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 二次多项式的特征和与混合情形 `A_2`

本文件先证明两个标准求和：

* `sum_etaC_sq_sub`：`D ≠ 0` 时 `Σ_w η(w²−D) = −1`。
  证明：锥曲线 `{(w,u):u²=w²−D}` 与 `{(s,t):st=D}` 双射，
  后者有 `q−1` 个点；而点数 `= q + Σ_w η(w²−D)`（`card_pts_eq`）。
* `sum_etaC_quadratic`：`A ≠ 0`、判别式 `B²−4AC ≠ 0` 时
  `Σ_v η(Av²+Bv+C) = −η(A)`（配方 + 上一条）。

它们用于混合三次模 `A_2` 的仿射平面和计算。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **锥曲线计数**：`Σ_w η(w²−D) = −1`（`D ≠ 0`）。 -/
theorem sum_etaC_sq_sub (hk : ringChar k ≠ 2) {D : k} (hD : D ≠ 0) :
    (∑ w : k, etaC k (w ^ 2 - D)) = -1 := by
  classical
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  -- 锥曲线点数 `q−1`
  have hcard : (univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)).card
      = Fintype.card k - 1 := by
    have hbij : (univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)).card
        = (univ.erase (0 : k)).card := by
      refine Finset.card_bij
        (fun p (_ : p ∈ univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)) =>
          p.1 - p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hzero
        have hpe : p.1 = p.2 := sub_eq_zero.mp hzero
        have h' : p.2 ^ 2 - (p.2 ^ 2 - D) = 0 := sub_eq_zero.mpr (by rw [hpe] at hp; exact hp.2)
        have hD0 : D = 0 := by
          calc D = p.2 ^ 2 - (p.2 ^ 2 - D) := by ring
            _ = 0 := h'
        exact hD hD0
      · intro p hp q hq hpq
        rw [Finset.mem_filter] at hp hq
        have hs0 : p.1 - p.2 ≠ 0 := by
          intro hzero
          have hpe : p.1 = p.2 := sub_eq_zero.mp hzero
          have h' : p.2 ^ 2 - (p.2 ^ 2 - D) = 0 :=
            sub_eq_zero.mpr (by rw [hpe] at hp; exact hp.2)
          have hD0 : D = 0 := by
            calc D = p.2 ^ 2 - (p.2 ^ 2 - D) := by ring
              _ = 0 := h'
          exact hD hD0
        have hpD : (p.1 - p.2) * (p.1 + p.2) = D := by
          have h1 : p.1 ^ 2 = p.2 ^ 2 + D := by
            calc p.1 ^ 2 = (p.1 ^ 2 - D) + D := by ring
              _ = p.2 ^ 2 + D := by rw [← hp.2]
          calc (p.1 - p.2) * (p.1 + p.2) = p.1 ^ 2 - p.2 ^ 2 := by ring
            _ = D := by rw [h1]; ring
        have hqD : (q.1 - q.2) * (q.1 + q.2) = D := by
          have h1 : q.1 ^ 2 = q.2 ^ 2 + D := by
            calc q.1 ^ 2 = (q.1 ^ 2 - D) + D := by ring
              _ = q.2 ^ 2 + D := by rw [← hq.2]
          calc (q.1 - q.2) * (q.1 + q.2) = q.1 ^ 2 - q.2 ^ 2 := by ring
            _ = D := by rw [h1]; ring
        have hpsum : p.1 + p.2 = q.1 + q.2 := by
          have h1 : p.1 + p.2 = D / (p.1 - p.2) := by
            rw [eq_div_iff hs0, mul_comm]
            exact hpD
          have h2' : q.1 + q.2 = D / (p.1 - p.2) := by
            rw [eq_div_iff hs0, hpq, mul_comm]
            exact hqD
          rw [h1, h2']
        have hdiff : p.1 - p.2 = q.1 - q.2 := hpq
        have h2p : 2 * p.1 = 2 * q.1 := by
          calc 2 * p.1 = (p.1 + p.2) + (p.1 - p.2) := by ring
            _ = (q.1 + q.2) + (q.1 - q.2) := by rw [hpsum, hdiff]
            _ = 2 * q.1 := by ring
        have h2p2 : 2 * p.2 = 2 * q.2 := by
          calc 2 * p.2 = (p.1 + p.2) - (p.1 - p.2) := by ring
            _ = (q.1 + q.2) - (q.1 - q.2) := by rw [hpsum, hdiff]
            _ = 2 * q.2 := by ring
        exact Prod.ext (mul_left_cancel₀ h2 h2p) (mul_left_cancel₀ h2 h2p2)
      · intro s hs
        rw [Finset.mem_erase] at hs
        obtain ⟨hs0, -⟩ := hs
        refine ⟨((s + D / s) / 2, (D / s - s) / 2), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          field_simp
          ring
        · field_simp
          ring
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : k)), Finset.card_univ]
  -- 点数 = q + Ση
  have hpt := card_pts_eq (K := k) hk (fun w : k => w ^ 2 - D)
  rw [hcard] at hpt
  have hq1 : (1 : ℕ) ≤ Fintype.card k := Fintype.card_pos
  have hsub : ((Fintype.card k - 1 : ℕ) : ℤ) = (Fintype.card k : ℤ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [hsub] at hpt
  have hsum : ((∑ x : k, quadraticChar k (x ^ 2 - D) : ℤ)) = -1 := by
    linarith [hpt]
  rw [show (∑ w : k, etaC k (w ^ 2 - D))
      = (((∑ x : k, quadraticChar k (x ^ 2 - D) : ℤ)) : ℂ) from by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun x _ => etaC_apply (F := k) (x ^ 2 - D))]
  rw [hsum]
  norm_num

/-- **一般二次特征和**：`Σ_v η(Av²+Bv+C) = −η(A)`（`A≠0`、判别式非零）。 -/
theorem sum_etaC_quadratic (hk : ringChar k ≠ 2) {A B C : k} (hA : A ≠ 0)
    (hΔ : B ^ 2 - 4 * A * C ≠ 0) :
    (∑ v : k, etaC k (A * v ^ 2 + B * v + C)) = -etaC k A := by
  classical
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have h2A : (2 * A) ≠ 0 := mul_ne_zero h2 hA
  have h4A2 : (4 * A ^ 2) ≠ 0 := by
    have h4 : (4 : k) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hA)
  set D : k := (B ^ 2 - 4 * A * C) / (4 * A ^ 2) with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]
    exact div_ne_zero hΔ h4A2
  have hcomp : ∀ v : k, A * v ^ 2 + B * v + C
      = A * ((v + B / (2 * A)) ^ 2 - D) := by
    intro v
    rw [hDdef]
    have h4 : (4 : k) ≠ 0 := by
      have h : (4 : k) = 2 * 2 := by norm_num
      rw [h]
      exact mul_ne_zero h2 h2
    have e1' : ∀ X : k, X * (4 : k)⁻¹ * 16 = X * 4 := by
      intro X
      rw [mul_assoc, show (4 : k)⁻¹ * 16 = 4 by
        rw [show (16 : k) = 4 * 4 by norm_num, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]]
    have e2' : ∀ X : k, X * (4 : k)⁻¹ * 4 = X := by
      intro X
      rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]
    field_simp [h2, hA, h2A, h4A2]
    ring
  have hstep : (∑ v : k, etaC k (A * v ^ 2 + B * v + C))
      = etaC k A * ∑ v : k, etaC k ((v + B / (2 * A)) ^ 2 - D) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [hcomp v, map_mul])
  have hbij : Function.Bijective (fun v : k => v + B / (2 * A)) := by
    refine ⟨?_, fun x => ⟨x - B / (2 * A), by ring⟩⟩
    intro u v huv
    have := congrArg (fun t => t - B / (2 * A)) huv
    simpa using this
  have hshift : (∑ v : k, etaC k ((v + B / (2 * A)) ^ 2 - D))
      = ∑ x : k, etaC k (x ^ 2 - D) :=
    Fintype.sum_bijective (fun v : k => v + B / (2 * A)) hbij _ _
      (fun v => rfl)
  rw [hstep, hshift, sum_etaC_sq_sub hk hD]
  ring

section NormLinear

/-- 二次模的线性多项式范数：`N(u+vγ)=u²−αuv+βv²`（`g=X²+αX+β`）。 -/
theorem norm_root_linear {g : k[X]} [Fact (Irreducible g)] (hg : g.Monic)
    {α β : k} (hgαβ : g = X ^ 2 + C α * X + C β) (u v : k) :
    Algebra.norm k (aeval (AdjoinRoot.root g) (C u + C v * X))
      = u ^ 2 - α * u * v + β * v ^ 2 := by
  classical
  set γ := AdjoinRoot.root g with hγdef
  have hmin : minpoly k γ = g := by
    rw [hγdef, ← AdjoinRoot.powerBasis_gen hg.ne_zero]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hg
  have hdeg2 : (X ^ 2 + C α * X + C β : k[X]).natDegree = 2 := by
    rw [show (X ^ 2 : k[X]) = C (1 : k) * X ^ 2 by simp]
    exact natDegree_quadratic one_ne_zero
  have hfin : Module.finrank k (AdjoinRoot g) = 2 := by
    change Module.finrank k (k[X] ⧸ Ideal.span {g}) = 2
    rw [finrank_quotient_span_eq_natDegree, hgαβ]
    exact hdeg2
  have hgen : (AdjoinRoot.powerBasis hg.ne_zero).gen = γ :=
    AdjoinRoot.powerBasis_gen hg.ne_zero
  by_cases hv : v = 0
  · subst hv
    have hz : aeval γ (C u + C (0 : k) * X) = algebraMap k (AdjoinRoot g) u := by
      simp
    rw [hz, Algebra.norm_algebraMap, hfin]
    ring
  · have hpoly : (C u + C v * X : k[X]) = C (-v) * (C (-(u / v)) - X) := by
      rw [mul_sub, ← C_mul, show (-v) * (-(u / v)) = u by field_simp]
      simp only [C_neg]
      ring
    have hz : aeval γ (C u + C v * X) = (algebraMap k (AdjoinRoot g) (-v)) *
        (algebraMap k (AdjoinRoot g) (-(u / v)) - γ) := by
      rw [hpoly, map_mul, map_sub]
      simp
    have hnb := norm_powerBasis_sub (AdjoinRoot.powerBasis hg.ne_zero) (-(u / v))
    rw [hgen] at hnb
    rw [hz, map_mul, Algebra.norm_algebraMap, hfin, hnb, hmin, hgαβ]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    field_simp
    ring

/-- `AdjoinRoot g`（`g` 首一二次）的基数：`q²`。 -/
theorem card_adjoinRoot_quadratic {g : k[X]} [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] (hg : g.Monic) {α β : k}
    (hgαβ : g = X ^ 2 + C α * X + C β) :
    Fintype.card (AdjoinRoot g) = Fintype.card k ^ 2 := by
  haveI : Module.Finite k (AdjoinRoot g) := hg.finite_adjoinRoot
  have hdeg2 : (X ^ 2 + C α * X + C β : k[X]).natDegree = 2 := by
    rw [show (X ^ 2 : k[X]) = C (1 : k) * X ^ 2 by simp]
    exact natDegree_quadratic one_ne_zero
  have hfin : Module.finrank k (AdjoinRoot g) = 2 := by
    change Module.finrank k (k[X] ⧸ Ideal.span {g}) = 2
    rw [finrank_quotient_span_eq_natDegree, hgαβ]
    exact hdeg2
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := k), hfin,
    Nat.card_eq_fintype_card]

/-- `η_{k(γ)}(u+vγ) = η_k(u²−αuv+βv²)`。 -/
theorem etaC_aeval_root_linear {g : k[X]} [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)] (hg : g.Monic) {α β : k}
    (hgαβ : g = X ^ 2 + C α * X + C β) (hk : ringChar k ≠ 2) (u v : k) :
    etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C u + C v * X))
      = etaC k (u ^ 2 - α * u * v + β * v ^ 2) := by
  rw [etaC_apply, etaC_apply,
    quadraticChar_norm (k := k) (K := AdjoinRoot g) hk 2 (by norm_num)
      (card_adjoinRoot_quadratic hg hgαβ),
    norm_root_linear hg hgαβ u v]

/-- 线性范数上的内层和：`Σ_v η(e v² − s(α+2c)v + s²)`。 -/
theorem sum_etaC_norm_line (hk : ringChar k ≠ 2) {e : k} (he : e ≠ 0)
    {α β c : k} (he_def : e = c ^ 2 + α * c + β) (hdisc : α ^ 2 - 4 * β ≠ 0) (s : k) :
    (∑ v : k, etaC k (e * v ^ 2 - s * (α + 2 * c) * v + s ^ 2))
      = if s = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e := by
  classical
  by_cases hs : s = 0
  · subst hs
    rw [if_pos rfl]
    have hterm : ∀ v : k, etaC k (e * v ^ 2 - 0 * (α + 2 * c) * v + 0 ^ 2)
        = etaC k e * etaC k (v ^ 2) := by
      intro v
      rw [← map_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.mul_sum]
    have hsq : (∑ v : k, etaC k (v ^ 2)) = (Fintype.card k - 1 : ℂ) := by
      rw [← sum_etaC_sq]
      exact Finset.sum_congr rfl (fun v _ => by rw [pow_two, ← map_mul])
    rw [hsq]
    ring
  · rw [if_neg hs]
    have hΔ : (-(s * (α + 2 * c))) ^ 2 - 4 * e * s ^ 2 = s ^ 2 * (α ^ 2 - 4 * β) := by
      rw [he_def]
      ring
    have hΔ' : (-(s * (α + 2 * c))) ^ 2 - 4 * e * s ^ 2 ≠ 0 := by
      rw [hΔ]
      exact mul_ne_zero (pow_ne_zero 2 hs) hdisc
    have h := sum_etaC_quadratic (k := k) hk (A := e) (B := -(s * (α + 2 * c)))
      (C := s ^ 2) he hΔ'
    convert h using 2 <;> ring

/-- 仿射重参数化：`(a₀,a₁) ↦ (P(c), a₁−α)` 是 `k²` 上的双射，
并把 `a₀−β` 化为 `(t−e)−(a₁−α)c`（其中 `e = c²+αc+β = g(c)`）。 -/
theorem sum_fin2_reindex (c e α β : k) (he : e = c ^ 2 + α * c + β)
    (F : k → k → k → ℂ) :
    (∑ a : Fin 2 → k, F (c ^ 2 + a 0 + a 1 * c) (a 0 - β) (a 1 - α))
      = ∑ t : k, ∑ v : k, F t (t - e - v * c) v := by
  classical
  let φ : (Fin 2 → k) → k × k := fun a => (c ^ 2 + a 0 + a 1 * c, a 1 - α)
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b h
      have hv : a 1 - α = b 1 - α := congrArg Prod.snd h
      have ht : c ^ 2 + a 0 + a 1 * c = c ^ 2 + b 0 + b 1 * c := congrArg Prod.fst h
      have h1 : a 1 = b 1 := by
        have := congrArg (fun x => x + α) hv
        simpa using this
      have h0 : a 0 = b 0 := by
        have h' := ht
        rw [h1] at h'
        exact add_left_cancel (add_right_cancel h')
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro p
      refine ⟨![p.1 - c ^ 2 - p.2 * c - α * c, p.2 + α], ?_⟩
      ext <;> simp [φ] <;> ring
  have hfg : ∀ a, F (c ^ 2 + a 0 + a 1 * c) (a 0 - β) (a 1 - α)
      = (fun p : k × k => F p.1 (p.1 - e - p.2 * c) p.2) (φ a) := by
    intro a
    show F (c ^ 2 + a 0 + a 1 * c) (a 0 - β) (a 1 - α)
      = F (c ^ 2 + a 0 + a 1 * c) ((c ^ 2 + a 0 + a 1 * c) - e - (a 1 - α) * c) (a 1 - α)
    rw [show a 0 - β = (c ^ 2 + a 0 + a 1 * c) - e - (a 1 - α) * c by
      rw [he]
      ring]
  calc (∑ a : Fin 2 → k, F (c ^ 2 + a 0 + a 1 * c) (a 0 - β) (a 1 - α))
      = ∑ p : k × k, F p.1 (p.1 - e - p.2 * c) p.2 :=
        Fintype.sum_bijective φ hφ _ _ hfg
    _ = ∑ t : k, ∑ v : k, F t (t - e - v * c) v := Fintype.sum_prod_type _

/-- 去掉一个元素后的二次特征和：`Σ_{t≠e} η(t) = −η(e)`。 -/
theorem sum_etaC_erase_eq_neg (hk : ringChar k ≠ 2) (e : k) :
    (∑ t ∈ (Finset.univ : Finset k).erase e, etaC k t) = -etaC k e := by
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset k)) (f := etaC k)
    (Finset.mem_univ e)
  rw [sum_etaC_eq_zero hk] at hsplit
  linear_combination hsplit

/-- **混合情形的 `A_2 = q`**：`χ_{(X−c)·g}` 的二次特征和等于基域大小。 -/
theorem A2_mixed_eq_card (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {α β : k} (hgαβ : g = X ^ 2 + C α * X + C β) (hk : ringChar k ≠ 2) :
    AQ (chiResC ((X - C c) * g)) 2 = (Fintype.card k : ℂ) := by
  classical
  set e : k := c ^ 2 + α * c + β with he
  -- `g` 在 `k` 中无根（次数为 `2 ≠ 1`）
  have hno_root : ∀ t : k, g.eval t ≠ 0 := fun t =>
    Irreducible.not_isRoot_of_natDegree_ne_one hirr (by rw [hdeg]; norm_num)
  -- `e = g(c) ≠ 0`
  have he0 : e ≠ 0 := by
    have h := hno_root c
    rw [hgαβ] at h
    rw [he]
    simpa using h
  -- 判别式非零：否则 `−α/2` 是 `g` 的根
  have hdisc : α ^ 2 - 4 * β ≠ 0 := by
    intro h
    have hroot : g.eval (-α / 2) = 0 := by
      rw [hgαβ]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
      have h4 : (4 : k) ≠ 0 := by
        rw [show (4 : k) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      field_simp
      linear_combination -h
    exact hno_root (-α / 2) hroot
  -- 展开为 `k²` 上的和，并把两项都化到仿射平面
  rw [AQ_two_mixed_eq_eta_sum c g hg hirr hdeg hk]
  have hterm : ∀ a : Fin 2 → k,
      etaC k ((monicOfG 2 a).eval c)
          * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (monicOfG 2 a))
        = etaC k (c ^ 2 + a 0 + a 1 * c)
          * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C (a 0 - β) + C (a 1 - α) * X)) := by
    intro a
    have hmonic : monicOfG 2 a = X ^ 2 + C (a 0) + C (a 1) * X := by
      simp only [monicOfG, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        mul_one]
      ring
    -- `γ² + αγ + β = 0`
    have hrel : AdjoinRoot.root g ^ 2
          + algebraMap k (AdjoinRoot g) α * AdjoinRoot.root g
          + algebraMap k (AdjoinRoot g) β = 0 := by
      have h0 : aeval (AdjoinRoot.root g) g = 0 := by
        rw [aeval_def, AdjoinRoot.algebraMap_eq]
        exact AdjoinRoot.eval₂_root g
      have h0' : aeval (AdjoinRoot.root g) (X ^ 2 + C α * X + C β) = 0 := by
        rw [← hgαβ]
        exact h0
      simpa using h0'
    have hleft : aeval (AdjoinRoot.root g) (monicOfG 2 a)
        = AdjoinRoot.root g ^ 2 + algebraMap k (AdjoinRoot g) (a 0)
          + algebraMap k (AdjoinRoot g) (a 1) * AdjoinRoot.root g := by
      rw [hmonic]
      simp
    have hright : aeval (AdjoinRoot.root g) (C (a 0 - β) + C (a 1 - α) * X)
        = algebraMap k (AdjoinRoot g) (a 0 - β)
          + algebraMap k (AdjoinRoot g) (a 1 - α) * AdjoinRoot.root g := by
      simp
    have harg : aeval (AdjoinRoot.root g) (monicOfG 2 a)
        = aeval (AdjoinRoot.root g) (C (a 0 - β) + C (a 1 - α) * X) := by
      rw [hleft, hright, map_sub, map_sub]
      linear_combination hrel
    rw [eval_monicOfG_two, harg]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  -- 仿射重参数化 `(a₀,a₁) ↦ (t,v) = (P(c), a₁−α)`
  rw [show (∑ a : Fin 2 → k, etaC k (c ^ 2 + a 0 + a 1 * c)
        * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C (a 0 - β) + C (a 1 - α) * X)))
      = ∑ t : k, ∑ v : k, etaC k t
        * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C (t - e - v * c) + C v * X)) from
    sum_fin2_reindex c e α β he
      (fun t u v => etaC k t * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C u + C v * X)))]
  -- 内层求和：线性范数上的二次特征和
  have hinner : ∀ t : k,
      (∑ v : k, etaC k t
          * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C (t - e - v * c) + C v * X)))
        = etaC k t * (if t - e = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e) := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∀ v : k,
        etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (C (t - e - v * c) + C v * X))
          = etaC k ((t - e - v * c) ^ 2 - α * (t - e - v * c) * v + β * v ^ 2) :=
      fun v => etaC_aeval_root_linear (g := g) hg hgαβ hk (t - e - v * c) v
    simp_rw [h1]
    have h2 : ∀ v : k, (t - e - v * c) ^ 2 - α * (t - e - v * c) * v + β * v ^ 2
        = e * v ^ 2 - (t - e) * (α + 2 * c) * v + (t - e) ^ 2 := by
      intro v
      rw [he]
      ring
    simp_rw [h2]
    exact sum_etaC_norm_line (k := k) (e := e) (α := α) (β := β) (c := c)
      hk he0 he hdisc (t - e)
  simp_rw [hinner]
  -- 外层求和：`s = 0` 与 `s ≠ 0` 两部分
  have houter : (∑ t : k, etaC k t
        * (if t - e = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e))
      = (Fintype.card k : ℂ) := by
    have hf_e : etaC k e
          * (if e - e = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e)
        = etaC k e * ((Fintype.card k - 1 : ℂ) * etaC k e) := by
      rw [sub_self, if_pos rfl]
    have hf_erase : (∑ t ∈ (Finset.univ : Finset k).erase e,
          etaC k t * (if t - e = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e))
        = (∑ t ∈ (Finset.univ : Finset k).erase e, etaC k t) * (-etaC k e) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_erase] at ht
      rw [if_neg (sub_ne_zero.mpr ht.1)]
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset k))
      (f := fun t => etaC k t
        * (if t - e = 0 then (Fintype.card k - 1 : ℂ) * etaC k e else -etaC k e))
      (Finset.mem_univ e)
    rw [← hsplit, hf_erase, hf_e, sum_etaC_erase_eq_neg hk e]
    have hsq : etaC k e * etaC k e = 1 := etaC_sq_eq_one e he0
    calc -etaC k e * -etaC k e + etaC k e * ((Fintype.card k - 1 : ℂ) * etaC k e)
        = (etaC k e * etaC k e) * (Fintype.card k - 1 : ℂ) + etaC k e * etaC k e := by
          ring
      _ = (Fintype.card k - 1 : ℂ) + 1 := by rw [hsq]; ring
      _ = (Fintype.card k : ℂ) := by
          have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
          push_cast
          ring
  exact houter

end NormLinear

end FormalDerivativeRiemann
