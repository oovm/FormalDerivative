import FormalDerivativeParity.Problems.F3TraceHighEnd
import Mathlib

/-!
# 固定三元域高次端候选集的量化

承接 `F3TraceHighEnd`。本模块把蓝图 §2 的量化声明逐步机器化，避免域扩张实例摩擦：

* `trace_surjective_zmod3`：迹 $\operatorname{Tr}_{\mathbb F_{3^n}/\mathbb F_3}$ 满射（有限域可分）；
* `exists_trace_one`：每个 $n>0$ 都有 $\beta$ 使 $\operatorname{Tr}(\beta)=1$——合法高次端非空。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

/-- 迹满射：有限域扩张可分，`Algebra.trace_surjective` 适用。 -/
theorem trace_surjective_zmod3 {n : ℕ} (hn : 0 < n) :
    Function.Surjective (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  exact Algebra.trace_surjective (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)

/-- **合法高次端非空**：每个 $n>0$ 存在 $\beta\in\mathbb F_{3^n}$ 使 $\operatorname{Tr}(\beta)=1$。 -/
theorem exists_trace_one {n : ℕ} (hn : 0 < n) :
    ∃ β : FiniteField.Extension (ZMod 3) 3 n,
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  obtain ⟨β, hβ⟩ := trace_surjective_zmod3 hn 1
  exact ⟨β, hβ⟩

/-- **迹为 1 的纤维基数 $3^{n-1}$**：纤维与核平移等价，秩零化度给 $\#\ker=3^n/3$。 -/
theorem card_trace_one {n : ℕ} (hn : 0 < n) :
    Nat.card {β : FiniteField.Extension (ZMod 3) 3 n //
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1} = 3 ^ (n - 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨β₀, hb₀⟩ := exists_trace_one hn
  have hcard : Nat.card {β : FiniteField.Extension (ZMod 3) 3 n //
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1} =
      Nat.card (LinearMap.ker (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) := by
    refine Nat.card_congr ⟨fun β => ⟨β - β₀, by
        rw [LinearMap.mem_ker, LinearMap.map_sub, β.prop, hb₀, sub_self]⟩,
      fun γ => ⟨β₀ + γ, by
        have hγ : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ = 0 :=
          LinearMap.mem_ker.mp γ.prop
        rw [LinearMap.map_add, hb₀, hγ, add_zero]⟩,
      fun β => by ext; simp only [Subtype.coe_mk]; rw [add_comm, sub_add_cancel],
      fun γ => by ext; simp only [Subtype.coe_mk]; rw [add_sub_cancel_left]⟩
  have hfr : Module.finrank (ZMod 3)
      (LinearMap.ker (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))
    have hrange : Module.finrank (ZMod 3)
        (LinearMap.range (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n))) = 1 := by
      rw [LinearMap.range_eq_top.mpr (trace_surjective_zmod3 hn), finrank_top, Module.finrank_self]
    have hL : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
      have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
      simpa using this
    rw [hrange, hL] at hrn
    omega
  have h3 : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 3), h3, hfr]

end FormalDerivativeParity
