import Mathlib.Algebra.Polynomial.Div
import FormalDerivativeParity.Problems.DivisibilityCounts
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# 窗口类恒等式（引理 13.1 的 Lean 证书）

18 号蓝图 §12.5 第 2 项：把 §12.2（一）低段的关键双射形式化。设 $A$ 首一、
$\deg A = k \le n-2$，$a_A := F \bmod A$。则窗口 AP 类

$$\{P \in \mathcal M_{n-1} : A \mid P - F\}$$

经 $P \mapsto (P - a_A)/A$ 与 $\mathcal M_{n-1-k}$ 双射，逆为 $G \mapsto a_A + GA$。
于是窗口和 $T_A(F) = \sum_{P \in \text{类}} \Lambda(P)$ 逐字等于 SS Corollary 5.3 的
切片和 $\sum_{G \in \mathcal M_{n-1-k}} \Lambda(a_A + GA)$——低段"次首项约束是幻影"
的机器证书：类中元素自动首一 $n-1$ 次，无任何附加系数约束。

交付内容：

* `winApClass`：引理 13.1 第一参数化的等价（Equiv）；
* `card_winApSet`：窗口 AP 类恰有 $q^{\,n-1-k}$ 个元素；
* `winApSum_eq_slice`：任意权重在类上的和 = 在切片 $\mathcal M_{n-1-k}$ 上的和
  （特化权重为 `ppWeightG` 即 $T_A$ 的 SS Corollary 5.3 形态）。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K]

/-- 窗口 AP 类 $\{P \in \mathcal M_{n-1} : A \mid P - F\}$。 -/
abbrev winApSet (F : K[X]) (n : ℕ) (A : K[X]) : Type _ :=
  {P : K[X] // P.Monic ∧ P.natDegree = n - 1 ∧ A ∣ P - F}

/-- 规范代表元 $a_A + GA$（$a_A = F \bmod A$）。 -/
noncomputable def winApRep (F A G : K[X]) : K[X] := F %ₘ A + G * A

/-- 窗口 AP 类有限：与首一样本的子类型重排等价。 -/
noncomputable instance winApSetFintype (F : K[X]) (n : ℕ) (A : K[X]) :
    Fintype (winApSet F n A) := by
  classical
  have key : winApSet F n A ≃
      {P : {p : K[X] // p.Monic ∧ p.natDegree = n - 1} // A ∣ P.1 - F} :=
    ⟨fun P => ⟨⟨P.1, P.2.1, P.2.2.1⟩, P.2.2.2⟩, fun P => ⟨P.1.1, P.1.2.1, P.1.2.2, P.2⟩,
      fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  exact Fintype.ofEquiv _ key.symm

section Helpers

/-- 首一次数 $0$ 的多项式是 $1$，其模余数恒为零。 -/
theorem modByMonic_eq_zero_of_natDegree_eq_zero {A : K[X]} (hA : A.Monic)
    (h : A.natDegree = 0) (F : K[X]) : F %ₘ A = 0 := by
  have hc : A = 1 := by
    have h0 : A.coeff 0 = 1 := by
      rw [← h, hA.coeff_natDegree]
    rw [eq_C_of_natDegree_eq_zero h, h0, C_1]
  rw [hc, modByMonic_one]

/-- 余数次数低于窗口次数 $n-1$（零余数走 $\bot$ 分支）。 -/
theorem degree_modByMonic_lt_of_le {F A : K[X]} (hA : A.Monic) {k n : ℕ}
    (hk : A.natDegree = k) (hkn : k ≤ n - 2) :
    (F %ₘ A).degree < ((n - 1 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne (F %ₘ A) 0 with h0 | h0
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe _
  · refine (natDegree_lt_iff_degree_lt h0).mp ?_
    have hlt : (F %ₘ A).natDegree < k := by
      have hd := degree_modByMonic_lt F hA
      rw [degree_eq_natDegree hA.ne_zero, hk] at hd
      exact (natDegree_lt_iff_degree_lt h0).mpr hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have hk0 : k = 0 := by omega
      exact h0 (modByMonic_eq_zero_of_natDegree_eq_zero hA (by rw [hk, hk0]) F)
    · omega

/-- 带余除法的整除方向：$f - f \%ₘ g = g \cdot (f /ₘ g)$。 -/
theorem sub_modByMonic_eq_mul_divByMonic (f g : K[X]) :
    f - f %ₘ g = g * (f /ₘ g) := by
  have h := modByMonic_add_div f g
  rw [add_comm] at h
  exact (eq_sub_of_add_eq h).symm

/-- 首一除法定理：$g$ 首一且 $g \mid f$ 时 $f = g \cdot (f /ₘ g)$。 -/
theorem eq_mul_divByMonic_of_dvd {A B : K[X]} (hA : A.Monic) (h : A ∣ B) :
    B = A * (B /ₘ A) := by
  obtain ⟨H, hH⟩ := h
  rw [hH, Polynomial.mul_divByMonic_cancel_left H hA]

/-- 同余类成员判定：$A \mid P - F$ 推出 $A \mid P - (F \%ₘ A)$。 -/
theorem dvd_sub_monicRep {F A : K[X]} {P : K[X]} (hP : A ∣ P - F) :
    A ∣ P - F %ₘ A := by
  obtain ⟨H, hH⟩ := hP
  refine ⟨H + F /ₘ A, ?_⟩
  rw [mul_add, ← hH, ← sub_modByMonic_eq_mul_divByMonic F A]
  ring

end Helpers

/-- 引理 13.1（窗口类恒等式，第一参数化）：$P \mapsto (P - a_A) / A$ 是
$\{P \in \mathcal M_{n-1} : A \mid P - F\} \longleftrightarrow \mathcal M_{n-1-k}$
的双射，逆为 $G \mapsto a_A + GA$。 -/
noncomputable def winApClass (F : K[X]) {n k : ℕ} (A : K[X])
    (hA : A.Monic) (hk : A.natDegree = k) (hkn : k ≤ n - 2) :
    winApSet F n A ≃ {G : K[X] // G.Monic ∧ G.natDegree = n - 1 - k} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    have hAdeg : (F %ₘ A).degree < ((n - 1 : ℕ) : WithBot ℕ) :=
      degree_modByMonic_lt_of_le hA hk hkn
    have hsub : (P.1 - F %ₘ A).Monic ∧ (P.1 - F %ₘ A).natDegree = n - 1 :=
      monic_sub_of_degree_lt P.2.1 P.2.2.1 hAdeg
    have hdvd : A ∣ P.1 - F %ₘ A := dvd_sub_monicRep P.2.2.2
    exact ⟨(P.1 - F %ₘ A) /ₘ A,
      hA.of_mul_monic_left (by rw [← eq_mul_divByMonic_of_dvd hA hdvd]; exact hsub.1),
      by rw [natDegree_divByMonic _ hA, hsub.2, hk]⟩
  · intro G
    have hAdeg : (F %ₘ A).degree < ((n - 1 : ℕ) : WithBot ℕ) :=
      degree_modByMonic_lt_of_le hA hk hkn
    have hGA : (G.1 * A).Monic ∧ (G.1 * A).natDegree = n - 1 := by
      refine ⟨G.2.1.mul hA, ?_⟩
      rw [natDegree_mul G.2.1.ne_zero hA.ne_zero, G.2.2, hk,
        Nat.sub_add_cancel (by omega : k ≤ n - 1)]
    have hsum : (F %ₘ A + G.1 * A).Monic ∧ (F %ₘ A + G.1 * A).natDegree = n - 1 := by
      have h := monic_add_of_degree_lt hGA.1 hGA.2 hAdeg
      rw [add_comm]
      exact h
    have hdvd : A ∣ winApRep F A G.1 - F := by
      rw [winApRep]
      exact ⟨G.1 - F /ₘ A, by
        rw [mul_sub, mul_comm G.1 A, ← sub_modByMonic_eq_mul_divByMonic F A]
        ring⟩
    exact ⟨winApRep F A G.1, hsum.1, hsum.2, hdvd⟩
  · intro P
    apply Subtype.ext
    show winApRep F A ((P.1 - F %ₘ A) /ₘ A) = P.1
    rw [winApRep, mul_comm, ← eq_mul_divByMonic_of_dvd hA (dvd_sub_monicRep P.2.2.2)]
    ring
  · intro G
    apply Subtype.ext
    show ((winApRep F A G.1 - F %ₘ A) /ₘ A) = G.1
    rw [winApRep, add_sub_cancel_left, mul_comm, Polynomial.mul_divByMonic_cancel_left G.1 hA]

/-- 逆映射确实落在类里：$A \mid a_A + GA - F$。 -/
theorem winApRep_dvd (F : K[X]) {n k : ℕ} (A : K[X]) (hA : A.Monic) (hk : A.natDegree = k)
    (hkn : k ≤ n - 2) (G : {G : K[X] // G.Monic ∧ G.natDegree = n - 1 - k}) :
    A ∣ winApRep F A G.1 - F := by
  have h := ((winApClass F A hA hk hkn).symm G).2.2.2
  convert h using 1
  rfl

/-- 窗口 AP 类的基数：$q^{\,n-1-k}$。 -/
theorem card_winApSet (F : K[X]) {n k : ℕ} (A : K[X]) (hA : A.Monic) (hk : A.natDegree = k)
    (hkn : k ≤ n - 2) :
    Nat.card (winApSet F n A) = Fintype.card K ^ (n - 1 - k) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (winApClass F A hA hk hkn),
    card_monicDegree]

/-- 切片恒等式：任意权重 $w$ 在窗口 AP 类上的和等于 $\sum_{G \in \mathcal M_{n-1-k}}
w(a_A + GA)$。取 $w = \Lambda$（`ppWeightG`）即 $T_A(F)$ 的 SS Corollary 5.3 形态。 -/
theorem winApSum_eq_slice (F : K[X]) {n k : ℕ} (A : K[X]) (hA : A.Monic) (hk : A.natDegree = k)
    (hkn : k ≤ n - 2) (w : K[X] → ℕ) :
    ∑ P : winApSet F n A, w P.1 =
      ∑ G : {G : K[X] // G.Monic ∧ G.natDegree = n - 1 - k}, w (winApRep F A G.1) := by
  rw [← Equiv.sum_comp (winApClass F A hA hk hkn).symm (fun P => w P.1)]
  rfl

section Dual

/-- 次首系数约束切片（引理 13.1 第二参数化右端）：
$\{B\in\mathcal M_{n-k}: b(B)=f_{n-1}-b(A)-1\}$，$b$ 为次首系数。 -/
abbrev winDualSlice (F : K[X]) (n k : ℕ) (A : K[X]) : Type _ :=
  {B : K[X] // B.Monic ∧ B.natDegree = n - k ∧
    B.coeff (n - k - 1) = F.coeff (n - 1) - A.coeff (k - 1) - 1}

/-- 首一乘积的次首系数：$u,v\ge1$ 时 $(BA)_{u+v-1} = b(B)+b(A)$。
经 `Monic.nextCoeff_mul`（Mathlib 已证：首一时 $\operatorname{nextCoeff}$ 相加）。 -/
theorem coeff_mul_subleading {B A : K[X]} (u v : ℕ) (hB : B.Monic) (hBu : B.natDegree = u)
    (hA : A.Monic) (hAv : A.natDegree = v) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (B * A).coeff (u + v - 1) = B.coeff (u - 1) + A.coeff (v - 1) := by
  have hBA : (B * A).natDegree = u + v := by
    rw [natDegree_mul hB.ne_zero hA.ne_zero, hBu, hAv]
  have h1 : (B * A).nextCoeff = (B * A).coeff (u + v - 1) := by
    rw [nextCoeff, if_neg (by rw [hBA]; omega), hBA]
  have h2 : B.nextCoeff = B.coeff (u - 1) := by
    rw [nextCoeff, if_neg (by rw [hBu]; omega), hBu]
  have h3 : A.nextCoeff = A.coeff (v - 1) := by
    rw [nextCoeff, if_neg (by rw [hAv]; omega), hAv]
  rw [← h1, hB.nextCoeff_mul hA, h2, h3]

/-- 引理 13.1（窗口类恒等式，第二参数化）：$P\mapsto(F-P)/A$ 是
$\{P\in\mathcal M_{n-1}:A\mid P-F\}\longleftrightarrow
\{B\in\mathcal M_{n-k}:b(B)=f_{n-1}-b(A)-1\}$ 的双射，逆为 $B\mapsto F-BA$。
这是命题 13.4 高段"固定 $B$ 后 $A_0$ 的窗口化为单一仿射约束"的机器证书。 -/
noncomputable def winDualClass (F : K[X]) (hF : F.Monic) {n k : ℕ} (hn : F.natDegree = n)
    (A : K[X]) (hA : A.Monic) (hk : A.natDegree = k) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    winApSet F n A ≃ winDualSlice F n k A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    have hPdeg : P.1.degree < ((n : ℕ) : WithBot ℕ) := by
      have hn1 : n - 1 < n := Nat.sub_lt (by omega : 1 ≤ n) (by norm_num)
      rw [degree_eq_natDegree P.2.1.ne_zero, P.2.2.1]
      exact WithBot.coe_lt_coe.mpr hn1
    have hFP : (F - P.1).Monic ∧ (F - P.1).natDegree = n :=
      monic_sub_of_degree_lt hF hn hPdeg
    have hdvd : A ∣ F - P.1 := by
      rw [← neg_sub P.1 F]
      exact dvd_neg.mpr P.2.2.2
    have hBA : F - P.1 = A * ((F - P.1) /ₘ A) := eq_mul_divByMonic_of_dvd hA hdvd
    have hBm : ((F - P.1) /ₘ A).Monic :=
      hA.of_mul_monic_left (by rw [← hBA]; exact hFP.1)
    have hBu : ((F - P.1) /ₘ A).natDegree = n - k := by
      rw [natDegree_divByMonic _ hA, hFP.2, hk]
    have hprod : (A * ((F - P.1) /ₘ A)).coeff (n - 1)
        = ((F - P.1) /ₘ A).coeff (n - k - 1) + A.coeff (k - 1) := by
      have h1 : (((F - P.1) /ₘ A) * A).coeff ((n - k) + k - 1)
          = ((F - P.1) /ₘ A).coeff (n - k - 1) + A.coeff (k - 1) :=
        coeff_mul_subleading (n - k) k hBm hBu hA hk (by omega) hk1
      rw [show ((n - k) + k - 1) = n - 1 by omega, mul_comm] at h1
      exact h1
    have hcP : P.1.coeff (n - 1) = 1 := by
      have h := P.2.1.coeff_natDegree
      rw [P.2.2.1] at h
      exact h
    have hP : P.1 = F - A * ((F - P.1) /ₘ A) := by rw [← hBA]; ring
    rw [hP, coeff_sub, hprod] at hcP
    refine ⟨(F - P.1) /ₘ A, hBm, hBu, ?_⟩
    have h2 := sub_eq_iff_eq_add.mp hcP
    rw [h2]
    ring
  · intro B
    have hBAdeg : (B.1 * A).natDegree = n := by
      rw [natDegree_mul B.2.1.ne_zero hA.ne_zero, B.2.2.1, hk,
        Nat.sub_add_cancel (by omega : k ≤ n)]
    have hBAm : (B.1 * A).Monic := B.2.1.mul hA
    have hcn : (F - B.1 * A).coeff n = 0 := by
      rw [coeff_sub]
      rw [show F.coeff n = 1 from by rw [← hn]; exact hF.coeff_natDegree]
      rw [show (B.1 * A).coeff n = 1 from by
        have h := hBAm.coeff_natDegree
        rw [hBAdeg] at h
        exact h]
      norm_num
    have hprod : (B.1 * A).coeff (n - 1) = B.1.coeff (n - k - 1) + A.coeff (k - 1) := by
      have h1 : (B.1 * A).coeff ((n - k) + k - 1)
          = B.1.coeff (n - k - 1) + A.coeff (k - 1) :=
        coeff_mul_subleading (n - k) k B.2.1 B.2.2.1 hA hk (by omega) hk1
      rw [show ((n - k) + k - 1) = n - 1 by omega] at h1
      exact h1
    have hcn1 : (F - B.1 * A).coeff (n - 1) = 1 := by
      rw [coeff_sub, hprod, B.2.2.2]
      ring
    have hne : (F - B.1 * A) ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hcn1
      exact one_ne_zero hcn1.symm
    have hnd : (F - B.1 * A).natDegree = n - 1 := by
      refine Nat.le_antisymm ?_ ?_
      · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with h | h
        · rw [coeff_sub,
            coeff_eq_zero_of_natDegree_lt (by rw [hn]; omega : F.natDegree < m),
            coeff_eq_zero_of_natDegree_lt (by omega : (B.1 * A).natDegree < m)]
          simp
        · subst h
          exact hcn
      · by_contra hlt
        rw [coeff_eq_zero_of_natDegree_lt (by omega : (F - B.1 * A).natDegree < n - 1)] at hcn1
        exact one_ne_zero hcn1.symm
    refine ⟨F - B.1 * A, ⟨by
      rw [Monic, Polynomial.leadingCoeff, hnd]
      exact hcn1, hnd, ?_⟩⟩
    show A ∣ (F - B.1 * A) - F
    exact ⟨-B.1, by ring⟩
  · intro P
    apply Subtype.ext
    show F - ((F - P.1) /ₘ A) * A = P.1
    have hdvd : A ∣ F - P.1 := by
      rw [← neg_sub P.1 F]
      exact dvd_neg.mpr P.2.2.2
    rw [mul_comm, ← eq_mul_divByMonic_of_dvd hA hdvd]
    ring
  · intro B
    apply Subtype.ext
    show (F - (F - B.1 * A)) /ₘ A = B.1
    rw [sub_sub_cancel, mul_comm, Polynomial.mul_divByMonic_cancel_left B.1 hA]

/-- 对偶切片基数：$q^{\,n-k-1}$（与引理 13.1 第一参数化同值，经 `winDualClass` 转移）。 -/
theorem card_winDualSlice (F : K[X]) (hF : F.Monic) {n k : ℕ} (hn : F.natDegree = n)
    (A : K[X]) (hA : A.Monic) (hk : A.natDegree = k) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    Nat.card (winDualSlice F n k A) = Fintype.card K ^ (n - k - 1) := by
  rw [Nat.card_congr (winDualClass F hF hn A hA hk hk1 hkn).symm,
    card_winApSet F A hA hk hkn, show n - 1 - k = n - k - 1 by omega]

end Dual

end FormalDerivativeParity
