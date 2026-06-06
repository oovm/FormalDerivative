import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# 差积问题的分层组合下界

在基数为 `Q` 的有限剩余类集合中，`s` 内点的同余点对数为
`∑_c choose(m_c,2)`。把 `n+1` 个点中的一个从足够满的类移走，归纳得到
`∑_c choose(m_c,2) ≥ ∑_{j<n+1} j/Q`。

这里只证明组合下界；剩余类映射如何来自 `R/P^k`、以及如何同时构造各层取等点组，
由其他模块处理。
-/

namespace FormalDerivativeElementary

open Finset

attribute [local instance] Classical.propDecidable

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- 每个剩余类中的点数。 -/
def residueFiberCard (s : Finset ι) (f : ι → κ) (c : κ) : ℕ :=
  (s.filter fun i => f i = c).card

/-- 所有剩余类内部的无序点对总数。 -/
def residuePairCount (s : Finset ι) (f : ι → κ) : ℕ :=
  ∑ c : κ, (residueFiberCard s f c).choose 2

/-- `n` 个点在 `Q` 个类中的逐层下界 `∑_{j<n} floor(j/Q)`。 -/
def balancedPairLowerBound (Q n : ℕ) : ℕ :=
  ∑ j ∈ range n, j / Q

/-- 点数按剩余类分解。 -/
theorem card_eq_sum_residueFiberCard (s : Finset ι) (f : ι → κ) :
    s.card = ∑ c : κ, residueFiberCard s f c := by
  classical
  exact card_eq_sum_card_fiberwise (t := univ) (fun _ _ => mem_univ _)

/-- 从一个类中删去一个点时，该类的点对数恰好减少 `m-1`。 -/
private theorem choose_two_succ_sub_one {m : ℕ} (hm : 0 < m) :
    m.choose 2 = (m - 1).choose 2 + (m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ m => simp [Nat.choose_succ_succ, Nat.choose_one_right]; omega

/-- **每层的均分下界。** `Q` 是剩余类数且 `Q>0`。 -/
theorem residuePairCount_ge_balanced (Q : ℕ) (hQ : 0 < Q)
    (n : ℕ) (s : Finset ι) (f : ι → κ)
    (hcard : s.card = n) (hκ : Fintype.card κ = Q) :
    balancedPairLowerBound Q n ≤ residuePairCount s f := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [balancedPairLowerBound]
    | succ n =>
      have htotal : s.card = n + 1 := hcard
      have hexists : ∃ c : κ, n / Q < residueFiberCard s f c := by
        by_contra h
        push Not at h
        have hsum : ∑ c : κ, residueFiberCard s f c ≤ Q * (n / Q) := by
          calc
            ∑ c : κ, residueFiberCard s f c ≤ ∑ _c : κ, n / Q := by
              exact Finset.sum_le_sum fun c _ => h c
            _ = Q * (n / Q) := by simp [hκ, mul_comm]
        have hle : n + 1 ≤ Q * (n / Q) := by
          rw [← htotal, card_eq_sum_residueFiberCard (s := s) (f := f)]
          exact hsum
        have hdiv : Q * (n / Q) ≤ n := Nat.mul_div_le n Q
        have : n < n := lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans hle hdiv)
        exact (Nat.lt_irrefl n) this
      obtain ⟨c, hc⟩ := hexists
      have hdiv_nonneg : 0 ≤ n / Q := Nat.zero_le _
      have hc_pos : 0 < residueFiberCard s f c := lt_of_le_of_lt hdiv_nonneg hc
      obtain ⟨i, hi⟩ : ∃ i ∈ s, f i = c := by
        have hne : (s.filter fun i => f i = c).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hzero : residueFiberCard s f c = 0 := by
            simp [residueFiberCard, hempty]
          omega
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
      let t := s.erase i
      have hiS : i ∈ s := hi.1
      have htsub : t ⊂ s := Finset.erase_ssubset hiS
      have htcard : t.card = n := by
        simp [t, Finset.card_erase_of_mem hiS, htotal]
      have hIH := ih n (by omega) t htcard
      have hfibers : residueFiberCard t f c = residueFiberCard s f c - 1 := by
        unfold residueFiberCard t
        rw [Finset.filter_erase]
        have hi_filter : i ∈ s.filter (fun j => f j = c) := mem_filter.mpr ⟨hiS, hi.2⟩
        rw [Finset.card_erase_of_mem hi_filter]
      have hother : ∀ d : κ, d ≠ c →
          residueFiberCard t f d = residueFiberCard s f d := by
        intro d hd
        unfold residueFiberCard t
        rw [Finset.filter_erase]
        have hnot : i ∉ s.filter (fun j => f j = d) := by
          intro hi'
          have hfi : f i = d := (mem_filter.mp hi').2
          exact hd (hfi.symm.trans hi.2)
        rw [Finset.erase_eq_of_notMem hnot]
      have hsum : residuePairCount t f + (residueFiberCard s f c - 1) =
          residuePairCount s f := by
        unfold residuePairCount
        rw [← Finset.sum_erase_add (univ : Finset κ)
          (fun d => (residueFiberCard s f d).choose 2) (mem_univ c)]
        rw [← Finset.sum_erase_add (univ : Finset κ)
          (fun d => (residueFiberCard t f d).choose 2) (mem_univ c)]
        have herase : ∑ d ∈ (univ : Finset κ).erase c,
            (residueFiberCard t f d).choose 2 =
            ∑ d ∈ (univ : Finset κ).erase c,
              (residueFiberCard s f d).choose 2 := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [hother d ((Finset.mem_erase.mp hd).1)]
        rw [herase, hfibers, choose_two_succ_sub_one hc_pos]
        omega
      have hm_ge : n / Q ≤ residueFiberCard s f c - 1 := by omega
      have hrec : balancedPairLowerBound Q (n + 1) =
          balancedPairLowerBound Q n + n / Q := by
        simp [balancedPairLowerBound, Finset.sum_range_succ]
      rw [hrec]
      omega

/-- 四点、剩余类基数二时的逐层下界：第一层为 `1`，第二层为 `1`，
更高层为 `0`，总和为二。 -/
theorem balancedPairLowerBound_two_four :
    balancedPairLowerBound 2 4 = 2 := by
  norm_num [balancedPairLowerBound, Finset.sum_range_succ]

end FormalDerivativeElementary
