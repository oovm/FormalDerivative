import FormalDerivativeCollatz.CoupledTernarySeries

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 按三进余数去重。一个长度为 s 的二进分支只能提供一个终点余数。 -/
theorem arrival_residue_bound {s b : ℕ} {A : Finset ℕ}
    (hi : Set.InjOn (fun z => z % 3^b) A)
    (ha : ∀ z ∈ A, Arrival z s b) :
    A.card * 2^b ≤ 3^s := by
  classical
  let U := (range (2^s)).filter fun u => oddSteps s u = b
  have hu : A.image (fun z => z % 3^b) ⊆ U.image (shortcut^[s]) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have h := ha z hz
    have hp : 0 < z := by
      obtain ⟨v, hv, he, _⟩ := h
      exact he ▸ shortcut_pos_iterate hv s
    obtain ⟨u, hl, he, ho⟩ := (arrival_iff_binary hp).mp h
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hl, ho⟩, he⟩
  have hc := (card_le_card hu).trans card_image_le
  rw [card_image_of_injOn hi] at hc
  calc
    _ ≤ U.card * 2^b := Nat.mul_le_mul_right _ hc
    _ = ∑ _u ∈ U, 2^b := by simp
    _ = ∑ u ∈ U, 2^oddSteps s u :=
      sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
    _ ≤ ∑ u ∈ range (2^s), 2^oddSteps s u := sum_le_sum_of_subset (filter_subset _ _)
    _ = 3^s := branch_weight_sum s

/-- 允许不同的起点、分支、终点与实际时长，只固定奇步数和到达时限。 -/
theorem front_residue_bound {s b : ℕ} {A : Finset ℕ}
    (hi : Set.InjOn (fun z => z % 3^b) A)
    (ha : ∀ z ∈ A, z%3 ≠ 0 ∧ arrivalTime z b ≤ s) :
    A.card * 2^b ≤ 3^s :=
  arrival_residue_bound hi fun z hz => (arrival_iff_time (ha z hz).1).mpr (ha z hz).2

/-- 按偏导的二进分母加权，估计时限内所有最短记录的总贡献。 -/
theorem short_front_sum {b : ℕ} {A : Finset ℕ}
    (hi : Set.InjOn (fun z => z % 3^b) A) (hu : ∀ z ∈ A, z%3 ≠ 0) (s : ℕ) :
    ∑ z ∈ A.filter (fun z => arrivalTime z b ≤ s), (2:ℝ)^b / 2^arrivalTime z b
      ≤ 3 * (3/2:ℝ)^s := by
  have layer (k : ℕ) :
      ∑ z ∈ A.filter (fun z => arrivalTime z b = k), (2:ℝ)^b / 2^arrivalTime z b
        ≤ (3/2:ℝ)^k := by
    let L := A.filter fun z => arrivalTime z b = k
    have hc : L.card * 2^b ≤ 3^k :=
      front_residue_bound (hi.mono (show (↑L : Set ℕ) ⊆ ↑A from filter_subset _ _))
        fun z hz => ⟨hu z (mem_filter.mp hz).1, (mem_filter.mp hz).2.le⟩
    calc
      _ = ∑ _z ∈ L, (2:ℝ)^b / 2^k :=
        sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
      _ = (L.card : ℝ) * 2^b / 2^k := by simp [mul_div_assoc]
      _ ≤ _ := by rw [div_pow]; gcongr; exact_mod_cast hc
  induction s with
  | zero =>
    simp only [Nat.le_zero, pow_zero, mul_one]
    simpa using (layer 0).trans (show (3/2:ℝ)^0 ≤ 3 by norm_num)
  | succ s ih =>
    have he : A.filter (fun z => arrivalTime z b ≤ s+1) =
        A.filter (fun z => arrivalTime z b ≤ s) ∪ A.filter (fun z => arrivalTime z b = s+1) := by
      ext z
      simp only [mem_filter, mem_union, ← and_or_left, Nat.le_succ_iff]
    have hd : Disjoint (A.filter (fun z => arrivalTime z b ≤ s))
        (A.filter (fun z => arrivalTime z b = s+1)) := by
      apply disjoint_left.mpr
      intro z hz hw
      exact Nat.not_succ_le_self s ((mem_filter.mp hw).2.ge.trans (mem_filter.mp hz).2)
    rw [he, sum_union hd]
    refine (add_le_add ih (layer (s+1))).trans ?_
    rw [pow_succ]
    linarith

end FormalDerivativeCollatz.Coupling
