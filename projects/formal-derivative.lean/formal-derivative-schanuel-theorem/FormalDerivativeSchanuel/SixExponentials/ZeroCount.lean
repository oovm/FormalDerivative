import FormalDerivativeSchanuel.SixExponentials.NormalizeOn
import FormalDerivativeSchanuel.SixExponentials.RolleZeros

/-!
# 六指数定理：零点计数归纳

第五个逻辑块：有限实指数和的零点计数。

若 \(s\) 是非空有限频率集，\(\mu\) 在 \(s\) 上单射，\(c\) 在 \(s\) 上处处非零，
则
\[
f(t)=\sum_{i\in s}c_ie^{\mu_it}
\]
在 \(\mathbb R\) 上至多有 \(\#s-1\) 个互异零点；等价地，不存在
\(\#s\) 个互异零点。

证明对 \(s\) 归纳：除以 \(e^{\mu_at}\) 后零点不变，导数频率减少一项；
Rolle 定理把 \(\#s\) 个零点变成导数的 \(\#s-1\) 个零点，与归纳假设矛盾。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 零点计数归纳。 -/
theorem expSum_zero_count_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) :
    ∀ (μ c : ι → ℝ), s.Nonempty →
      (∀ i ∈ s, ∀ j ∈ s, μ i = μ j → i = j) →
      (∀ i ∈ s, c i ≠ 0) →
      ¬ ∃ t : Fin s.card → ℝ, StrictMono t ∧
        ∀ k, expSumOn s μ c (t k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro μ c hs
      obtain ⟨x, hx⟩ := hs
      simp at hx
  | insert a s ha ih =>
      intro μ c _ hμ hc
      by_cases hs' : s.Nonempty
      · -- 至少两项：用归一化、Rolle 与归纳假设
        rw [Finset.card_insert_of_notMem ha]
        rintro ⟨t, ht, hzero⟩
        let g : ℝ → ℝ := normalizeExpSumOn (insert a s) μ c a
        have hg_cont : Continuous g := continuous_normalizeExpSumOn _ _ _ _
        have hg_zero : ∀ k, g (t k) = 0 := by
          intro k
          exact (normalizeExpSumOn_eq_zero_iff _ _ _ _ (t k)).mpr (hzero k)
        obtain ⟨t', ht'_int, ht'_deriv⟩ :=
          exists_deriv_zero_between hg_cont ht hg_zero
        have ht'_mono : StrictMono t' := strictMono_of_mem_Ioo ht ht'_int
        let ν : ι → ℝ := fun i => μ i - μ a
        let d : ι → ℝ := fun i => c i * (μ i - μ a)
        have hν : ∀ i ∈ s, ∀ j ∈ s, ν i = ν j → i = j := by
          intro i hi j hj hij
          apply hμ i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
          dsimp [ν] at hij
          linarith
        have hd : ∀ i ∈ s, d i ≠ 0 := by
          intro i hi
          have hci : c i ≠ 0 := hc i (Finset.mem_insert_of_mem hi)
          have hμi : μ i - μ a ≠ 0 := by
            intro hzero
            have hμeq : μ i = μ a := sub_eq_zero.mp hzero
            have hia : i = a := hμ i (Finset.mem_insert_of_mem hi) a
              (Finset.mem_insert_self a s) hμeq
            exact ha (hia ▸ hi)
          exact mul_ne_zero hci hμi
        have hderiv_zero : ∀ k, expSumOn s ν d (t' k) = 0 := by
          intro k
          have h := ht'_deriv k
          have hderiv := (hasDerivAt_normalizeExpSumOn (insert a s) μ c a
            (Finset.mem_insert_self a s) (t' k)).deriv
          rw [hderiv] at h
          rw [Finset.erase_insert ha] at h
          dsimp [expSumOn, ν, d]
          simpa [mul_assoc, mul_left_comm, mul_comm] using h
        exact ih ν d hs' hν hd ⟨t', ht'_mono, hderiv_zero⟩
      · -- 单项：指数无零点
        have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hs0
        rw [Finset.card_insert_of_notMem ha]
        rintro ⟨t, ht, hzero⟩
        have h := hzero 0
        simp [expSumOn] at h
        have hc_a : c a ≠ 0 := hc a (Finset.mem_insert_self a ∅)
        exact hc_a h

end SixExponentials
end FormalDerivativeSchanuel
