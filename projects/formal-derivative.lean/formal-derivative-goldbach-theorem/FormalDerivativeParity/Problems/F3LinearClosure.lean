import FormalDerivativeParity.Problems.F3GaussCorrection

/-!
# 线性层收口：$U_1(1)$ 的初等归约与条件闭合

$n=3^k$。本模块把 `quadTwistSum 1 1`（线性层修正项 $T=-(1+U_1(1))/3$ 中的 $U$）
精确归约为 **Kloosterman 和**
$$K=\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1})).$$

归约的初等证明：令 $\varphi(t)=(t-1)^2t^{-1}=1+t+t^{-1}$。对每个 $s$，
$$\#\{t\ne0:\varphi(t)=s\}=\#\{t:t^2+(1-s)t+1=0\}=1+\tilde\chi(s^2+s),$$
因为配方后 $t^2+(1-s)t+1=(t+2+s)^2-(s^2+s)$，而 $y^2=D$ 的根数为
$1+\tilde\chi(D)$（$D=0$ 一根、非零平方两根、非平方零根）。于是
$$\sum_{t\ne0}\psi(\operatorname{Tr}(1+t+t^{-1}))
=\sum_s(1+\tilde\chi(s^2+s))\psi(\operatorname{Tr}s)
=0+U_1(1),$$
又左端 $=\psi(n)\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))$，即
$U_1(1)=\psi(n)\cdot K$。

由此，$|U_1(1)|\le2\sqrt{3^n}$ 等价于 Kloosterman 和的 Weil 界
$|K|\le2\sqrt{3^n}$。该平方根界是经典 Weil 定理（二阶 L 函数），
本模块**不证明**它，而是把它作为具名假设接收，并据此完成
`card_linearBadUnion_lt_of_max` 的条件闭合（$n\ge9$）。
-/

open Polynomial

set_option linter.style.haveILetI false

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

private abbrev L3 (n : ℕ) := FiniteField.Extension (ZMod 3) 3 n

/-- Kloosterman 和 $K=\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))$。 -/
noncomputable def kloostermanSum (n : ℕ) [NeZero n] [Fintype (L3 n)] : ℂ :=
  ∑ t ∈ (Finset.univ : Finset (L3 n)).erase 0,
    psi (Algebra.trace (ZMod 3) (L3 n) (t + t⁻¹))

/-- 迹 $1$ 的底域值等于 $n$。 -/
private lemma trace_one_eq {n : ℕ} [NeZero n] :
    Algebra.trace (ZMod 3) (L3 n) (1 : L3 n) = ((n : ℕ) : ZMod 3) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hfr : Module.finrank (ZMod 3) (L3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  rw [← map_one (algebraMap (ZMod 3) (L3 n)), Algebra.trace_algebraMap, hfr, nsmul_eq_mul,
    mul_one]

private lemma zmod3_eq_one_or_two {a : ZMod 3} (ha : a ≠ 0) : a = 1 ∨ a = 2 := by
  revert a
  decide

private lemma one_mul_one_zmod3 : (1 : ZMod 3) * 1 = 1 := by decide

private lemma two_mul_two_zmod3 : (2 : ZMod 3) * 2 = 1 := by decide

/-- 非零元素的二次特征为 $1$ 当且仅当它是平方。 -/
theorem chiTilde_eq_one_iff_isSquare {n : ℕ} [NeZero n] (hn : 0 < n) {x : L3 n}
    (hx : x ≠ 0) : chiTilde x = (1 : ℂ) ↔ IsSquare x := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  constructor
  · intro h
    have hN : Algebra.norm (ZMod 3) x = 1 := by
      rcases zmod3_eq_zero_one_two (Algebra.norm (ZMod 3) x) with h0 | h0 | h0
      · refine absurd ?_ (by rw [eta_zero]; norm_num : eta 0 ≠ (1 : ℂ))
        rw [← h0]; exact h
      · exact h0
      · refine absurd ?_ (by rw [eta_two]; norm_num : eta 2 ≠ (1 : ℂ))
        rw [← h0]; exact h
    have hmem : Algebra.norm (ZMod 3) ((Units.mk0 x hx : (L3 n)ˣ) : L3 n) = 1 := hN
    exact (isSquare_iff_norm_eq_one hn (Units.mk0 x hx)).mpr hmem
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hy)
    have hN : Algebra.norm (ZMod 3) x = 1 := by
      have h1 : Algebra.norm (ZMod 3) x =
          Algebra.norm (ZMod 3) y * Algebra.norm (ZMod 3) y := by
        rw [hy, map_mul]
      have hyval : Algebra.norm (ZMod 3) y = 1 ∨ Algebra.norm (ZMod 3) y = 2 := by
        refine zmod3_eq_one_or_two ?_
        intro hz
        exact hy0 (Algebra.norm_eq_zero_iff.mp hz)
      rw [h1]
      rcases hyval with h | h <;> rw [h]
      · rw [one_mul_one_zmod3]
      · rw [two_mul_two_zmod3]
    rw [chiTilde, hN, eta_one]

/-- $y^2=D$ 的解数为 $1+\tilde\chi(D)$。 -/
theorem card_sqRoot_finset {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n)
    (D : L3 n) :
    (((Finset.univ : Finset (L3 n)).filter (fun y => y ^ 2 = D)).card : ℂ) =
      1 + chiTilde D := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  rcases eq_or_ne D 0 with rfl | hD
  · have hset : (Finset.univ : Finset (L3 n)).filter (fun y => y ^ 2 = 0) = {0} := by
      ext y
      simp [pow_two]
    rw [hset, chiTilde_zero]
    norm_num
  · by_cases hs : IsSquare D
    · obtain ⟨y₀, hy₀⟩ := hs
      have hy₀ne : y₀ ≠ 0 := by
        rintro rfl
        exact hD (by simpa using hy₀)
      have hneg : y₀ ≠ -y₀ := by
        intro h
        apply hy₀ne
        have h2 : y₀ + y₀ = 0 := by linear_combination h
        have h3 : (2 : L3 n) * y₀ = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · haveI : CharP (L3 n) 3 :=
            charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
          have h5 := (CharP.cast_eq_zero_iff (L3 n) 3 2).mp h4
          omega
        · exact h4
      have hset : (Finset.univ : Finset (L3 n)).filter (fun y => y ^ 2 = D) =
          {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have h0 : (y - y₀) * (y + y₀) = 0 := by
            calc (y - y₀) * (y + y₀) = y ^ 2 - y₀ ^ 2 := by ring
              _ = 0 := by rw [hy, pow_two, ← hy₀]; ring
          rcases mul_eq_zero.mp h0 with h1 | h1
          · left; linear_combination h1
          · right; linear_combination h1
        · rintro (rfl | rfl)
          · rw [pow_two]; exact hy₀.symm
          · rw [neg_pow_two, pow_two, ← hy₀]
      have hcard : ({y₀, -y₀} : Finset (L3 n)).card = 2 := by
        exact Finset.card_pair hneg
      have hchi : chiTilde D = 1 :=
        (chiTilde_eq_one_iff_isSquare hn hD).mpr ⟨y₀, hy₀⟩
      rw [hset, hcard, hchi]
      norm_num
    · have hempty : (Finset.univ : Finset (L3 n)).filter (fun y => y ^ 2 = D) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        rw [pow_two] at hy
        exact hs ⟨y, hy.symm⟩
      have hchi : chiTilde D = -1 := by
        rcases chiTilde_ne_zero_eq_one_or_neg_one D hD with h | h
        · exact absurd ((chiTilde_eq_one_iff_isSquare hn hD).mp h) hs
        · exact h
      rw [hempty, hchi]
      norm_num

/-- 配方：$t^2+(1-s)t+1=(t+(2+s))^2-(s^2+s)$。 -/
private lemma quadratic_shift {n : ℕ} [NeZero n] (s t : L3 n) :
    t ^ 2 + (1 - s) * t + 1 =
      (t + (2 + s)) ^ 2 - (s ^ 2 + s) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  have h3 : (3 : L3 n) = 0 := by simpa using CharP.cast_eq_zero (L3 n) 3
  have expand : (t + (2 + s)) ^ 2 - (s ^ 2 + s) =
      t ^ 2 + (1 - s) * t + 1 + 3 * (t * s + t + 1 + s) := by ring
  rw [expand, h3]
  ring

/-- 二次方程纤维：$\#\{t:t^2+(1-s)t+1=0\}=1+\tilde\chi(s^2+s)$。 -/
theorem card_fiber_quadratic {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n)
    (s : L3 n) :
    (((Finset.univ : Finset (L3 n)).filter
      (fun t => t ^ 2 + (1 - s) * t + 1 = 0)).card : ℂ) =
      1 + chiTilde (s ^ 2 + s) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hbij : ((Finset.univ : Finset (L3 n)).filter
        (fun t => t ^ 2 + (1 - s) * t + 1 = 0)).card =
      ((Finset.univ : Finset (L3 n)).filter
        (fun y => y ^ 2 = s ^ 2 + s)).card := by
    refine Finset.card_nbij' (fun t => t + (2 + s)) (fun y => y - (2 + s)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [quadratic_shift] at ht
      linear_combination ht
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      rw [quadratic_shift]
      rw [sub_add_cancel]
      linear_combination hy
    · intro t _
      ring
    · intro y _
      ring
  rw [hbij, card_sqRoot_finset hn]

/-- $\varphi(t)=(t-1)^2t^{-1}$ 在 $t\ne0$ 上的纤维基数。 -/
theorem card_fiber_phi {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n)
    (s : L3 n) :
    ((((Finset.univ : Finset (L3 n)).erase 0).filter
      (fun t => (t - 1) ^ 2 * t⁻¹ = s)).card : ℂ) =
      1 + chiTilde (s ^ 2 + s) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  classical
  have hset : (((Finset.univ : Finset (L3 n)).erase 0).filter
        (fun t => (t - 1) ^ 2 * t⁻¹ = s)) =
      ((Finset.univ : Finset (L3 n)).filter
        (fun t => t ^ 2 + (1 - s) * t + 1 = 0)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨ht0, ht⟩
      have h1 : (t - 1) ^ 2 = s * t := by
        have h2 : (t - 1) ^ 2 * t⁻¹ * t = s * t := by rw [ht]
        rwa [mul_assoc, inv_mul_cancel₀ ht0, mul_one] at h2
      have h3 : (t - 1) ^ 2 = t ^ 2 + t + 1 := by
        have h3c : (3 : L3 n) = 0 := by simpa using CharP.cast_eq_zero (L3 n) 3
        have h2c : (2 : L3 n) = -1 := by linear_combination h3c
        calc (t - 1) ^ 2 = t ^ 2 - 2 * t + 1 := by ring
          _ = t ^ 2 + t + 1 := by rw [h2c]; ring
      linear_combination h1 - h3
    · intro ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        norm_num at ht
      refine ⟨ht0, ?_⟩
      have hst : s * t = t ^ 2 + t + 1 := by linear_combination -ht
      have h3 : (t - 1) ^ 2 = t ^ 2 + t + 1 := by
        have h3c : (3 : L3 n) = 0 := by simpa using CharP.cast_eq_zero (L3 n) 3
        have h2c : (2 : L3 n) = -1 := by linear_combination h3c
        calc (t - 1) ^ 2 = t ^ 2 - 2 * t + 1 := by ring
          _ = t ^ 2 + t + 1 := by rw [h2c]; ring
      have h1 : (t - 1) ^ 2 = s * t := by rw [h3, ← hst]
      rw [h1, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
  rw [hset, card_fiber_quadratic hn]

/-- **$U_1(1)$ 的 Kloosterman 归约**：
$\sum_v\psi(\operatorname{Tr}v)\tilde\chi(v(v+1))
=\psi(n)\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))$。 -/
theorem quadTwistSum_one_one_eq {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n) :
    quadTwistSum (n := n) 1 1 =
      psi ((n : ℕ) : ZMod 3) * kloostermanSum n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  classical
  have hU : quadTwistSum (n := n) 1 1 =
      ∑ v : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) v) * chiTilde (v * (v + 1)) := by
    unfold quadTwistSum
    simp only [one_mul, map_one]
  -- 纤维分解
  have hmaps : ∀ t ∈ (Finset.univ : Finset (L3 n)).erase 0,
      (t - 1) ^ 2 * t⁻¹ ∈ (Finset.univ : Finset (L3 n)) := by
    intro t _
    exact Finset.mem_univ _
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun t : L3 n => psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹)))
  have hinner : ∀ s : L3 n,
      (∑ t ∈ ((Finset.univ : Finset (L3 n)).erase 0).filter
        (fun t => (t - 1) ^ 2 * t⁻¹ = s),
        psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹))) =
      (1 + chiTilde (s ^ 2 + s)) * psi (Algebra.trace (ZMod 3) (L3 n) s) := by
    intro s
    have hconst : ∀ t ∈ ((Finset.univ : Finset (L3 n)).erase 0).filter
        (fun t => (t - 1) ^ 2 * t⁻¹ = s),
        psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹)) =
          psi (Algebra.trace (ZMod 3) (L3 n) s) := by
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_phi hn,
      mul_comm]
  -- 左端 = psi(n) * K
  have hK' : (∑ t ∈ (Finset.univ : Finset (L3 n)).erase 0,
        psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹))) =
      psi ((n : ℕ) : ZMod 3) * kloostermanSum n := by
    rw [kloostermanSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hφeq : (t - 1) ^ 2 * t⁻¹ = 1 + (t + t⁻¹) := by
      have h3c : (3 : L3 n) = 0 := by simpa using CharP.cast_eq_zero (L3 n) 3
      have h2c : (2 : L3 n) = -1 := by linear_combination h3c
      have h1 : (t - 1) ^ 2 = t ^ 2 + t + 1 := by
        calc (t - 1) ^ 2 = t ^ 2 - 2 * t + 1 := by ring
          _ = t ^ 2 + t + 1 := by rw [h2c]; ring
      have h2 : (t ^ 2 + t + 1) * t⁻¹ = 1 + (t + t⁻¹) := by
        have h2' : t ^ 2 + t + 1 = (1 + (t + t⁻¹)) * t := by
          field_simp [ht0]
          ring
        rw [h2', mul_assoc, mul_inv_cancel₀ ht0, mul_one]
      rw [h1, h2]
    rw [hφeq, map_add, trace_one_eq, psi_add]
  -- 右端 = sum (1+chi) psi
  have hK'2 : (∑ t ∈ (Finset.univ : Finset (L3 n)).erase 0,
        psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹))) =
      ∑ s : L3 n, (1 + chiTilde (s ^ 2 + s)) * psi (Algebra.trace (ZMod 3) (L3 n) s) := by
    rw [← hfib]
    exact Finset.sum_congr rfl (fun s _ => hinner s)
  have hsum1 : (∑ s : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) s)) = 0 := by
    simpa using sum_psi_trace_mul_ne (n := n) (1 : L3 n) one_ne_zero
  calc quadTwistSum (n := n) 1 1
      = ∑ s : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) s) * chiTilde (s * (s + 1)) := hU
    _ = ∑ s : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) s) * chiTilde (s ^ 2 + s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [show s * (s + 1) = s ^ 2 + s by ring]
    _ = (∑ s : L3 n, (1 + chiTilde (s ^ 2 + s)) * psi (Algebra.trace (ZMod 3) (L3 n) s))
        - ∑ s : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) s) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = (∑ t ∈ (Finset.univ : Finset (L3 n)).erase 0,
          psi (Algebra.trace (ZMod 3) (L3 n) ((t - 1) ^ 2 * t⁻¹))) - 0 := by
        rw [← hK'2, hsum1]
    _ = psi ((n : ℕ) : ZMod 3) * kloostermanSum n := by rw [sub_zero, hK']

/-- $\|\psi(a)\|=1$。 -/
private lemma norm_psi_eq_one (a : ZMod 3) : ‖psi a‖ = 1 := by
  have homega : ‖omega3‖ = 1 := by
    unfold omega3
    rw [Complex.norm_exp]
    norm_num
  rcases zmod3_eq_zero_one_two a with h | h | h
  · rw [h, psi_zero]; norm_num
  · rw [h, psi_one, homega]
  · rw [h, psi_two, norm_pow, homega, one_pow]

/-- **$U_1(1)$ 的平方根界**（Kloosterman 和 Weil 界假设下）：
$\|U_1(1)\|\le2\sqrt{3^n}$。 -/
theorem norm_quadTwistSum_le_of_kloosterman {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n)
    (hK : ‖kloostermanSum (n := n)‖ ≤ 2 * Real.sqrt ((3 : ℝ) ^ n)) :
    ‖quadTwistSum (n := n) 1 1‖ ≤ 2 * Real.sqrt ((3 : ℝ) ^ n) := by
  rw [quadTwistSum_one_one_eq hn, norm_mul, norm_psi_eq_one, one_mul]
  exact hK

/-- **$W$ 的模**：$\|W\|=3\sqrt{3^{n-1}}$。 -/
theorem norm_tripleSum_eq {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ =
      3 * Real.sqrt ((3 : ℝ) ^ (n - 1)) := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have hA2 : Real.sqrt ((3 : ℝ) ^ (n - 1)) ^ 2 = (3 : ℝ) ^ (n - 1) :=
    Real.sq_sqrt (by positivity)
  have h3n : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  have hsq : ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ ^ 2 =
      (3 * Real.sqrt ((3 : ℝ) ^ (n - 1))) ^ 2 := by
    rw [tripleSum_eq_gaussSum_mul hk hn, norm_mul, mul_pow, norm_gaussSum_sq hnpos hodd,
      norm_psi_sub_sq, h3n, mul_pow, hA2]
    ring
  calc ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖
      = Real.sqrt (‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((3 * Real.sqrt ((3 : ℝ) ^ (n - 1))) ^ 2) := by rw [hsq]
    _ = 3 * Real.sqrt ((3 : ℝ) ^ (n - 1)) :=
        Real.sqrt_sq (by positivity)

/-- **由 Kloosterman 和 Weil 界闭合线性层**（$n\ge9$）。

假设对 $n=3^k$ 有 Kloosterman 和的 Weil 界
$\bigl|\sum_{t\ne0}\psi(\operatorname{Tr}(t+t^{-1}))\bigr|\le2\sqrt{3^n}$，
则三个一次因子坏集的并严格小于迹 $1$ 集。证明用
`quadTwistSum_one_one_eq`、`norm_tripleSum_eq` 与
`card_linearBadUnion_lt_of_max` 的最大模判据；$n\ge9$ 给出
$\sqrt{3^{n-1}}\ge81$，从而 $25\cdot3\sqrt{3^{n-1}}<3^{n-1}$ 等三条不等式成立。 -/
theorem card_linearBadUnion_lt_of_kloosterman {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hk2 : 2 ≤ k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0)
    (hK : ‖kloostermanSum (n := n)‖ ≤ 2 * Real.sqrt ((3 : ℝ) ^ n)) :
    (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card <
      (traceOneSet n).card := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  set A : ℝ := Real.sqrt ((3 : ℝ) ^ (n - 1)) with hAdef
  set B : ℝ := Real.sqrt ((3 : ℝ) ^ n) with hBdef
  have hA2 : A ^ 2 = (3 : ℝ) ^ (n - 1) := Real.sq_sqrt (by positivity)
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  -- n ≥ 9，故 A ≥ 81
  have h9 : 9 ≤ n := by
    rw [hn]
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hA81 : (81 : ℝ) ≤ A := by
    have h8 : 8 ≤ n - 1 := by omega
    have hpow : (3 : ℝ) ^ 8 ≤ (3 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) h8
    rw [hAdef]
    rw [show (81 : ℝ) = Real.sqrt ((81 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    calc (81 : ℝ) ^ 2 = 6561 := by norm_num
      _ = (3 : ℝ) ^ 8 := by norm_num
      _ ≤ (3 : ℝ) ^ (n - 1) := hpow
  -- B = √3 · A ≤ 2A
  have hB2 : B = Real.sqrt 3 * A := by
    rw [hBdef, hAdef]
    rw [show (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hBle : B ≤ 2 * A := by
    rw [hB2]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith [hApos]
  -- 三条界
  have hSG : ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ = A := by
    rw [hAdef]
    exact norm_gaussCorrection (n := n) hk hn
  have hWb : ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ = 3 * A := by
    rw [hAdef]
    exact norm_tripleSum_eq hk hn
  have hU : ‖quadTwistSum (n := n) 1 1‖ ≤ 2 * B := norm_quadTwistSum_le_of_kloosterman hnpos hK
  have hT : ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ ≤ (1 + 2 * B) / 3 := by
    rw [norm_neg, norm_div]
    have h1' : ‖(1 : ℂ) + quadTwistSum (n := n) 1 1‖ ≤ 1 + 2 * B := by
      calc ‖(1 : ℂ) + quadTwistSum (n := n) 1 1‖
          ≤ ‖(1 : ℂ)‖ + ‖quadTwistSum (n := n) 1 1‖ := norm_add_le _ _
        _ ≤ 1 + 2 * B := by rw [norm_one]; linarith
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3]
    linarith
  -- 最大模判据
  refine card_linearBadUnion_lt_of_max hk hn H h0 h1 h2 ?_
  have hmax : max ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖
      (max ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖
        ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖) < A ^ 2 / 25 := by
    rw [max_lt_iff, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hSG]
      nlinarith [hA2, hA81]
    · have hT' : ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ ≤ (1 + 4 * A) / 3 := by
        calc ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ ≤ (1 + 2 * B) / 3 := hT
          _ ≤ (1 + 4 * A) / 3 := by linarith
      nlinarith [hA2, hA81, hT']
    · rw [hWb]
      nlinarith [hA2, hA81]
  have h25 : 25 * max ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖
      (max ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖
        ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖) < (3 : ℝ) ^ (n - 1) := by
    rw [← hA2]
    nlinarith [hmax]
  linarith

end FormalDerivativeParity
