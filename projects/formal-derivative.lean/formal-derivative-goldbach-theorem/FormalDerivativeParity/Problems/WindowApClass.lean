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

end FormalDerivativeParity
