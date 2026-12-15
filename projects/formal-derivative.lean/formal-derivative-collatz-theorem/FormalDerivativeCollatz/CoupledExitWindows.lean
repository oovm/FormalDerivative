import FormalDerivativeCollatz.CoupledExitWeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1600000

/-- 正权重出口恰好是出口中模九余四者。 -/
theorem exitWeight_pos_iff (z : ℕ) : 0 < exitWeight z ↔ SectionExit z ∧ z%9 = 4 := by
  classical
  have he : 2 ≤ exitOrder z ↔ 9 ∣ 2*z+1 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
      (by positivity : 2*z+1 ≠ 0)).symm
  by_cases hz : SectionExit z
  · simp only [exitWeight,hz,ite_true,true_and]
    omega
  simp [exitWeight,hz]

/-- 从任意时刻重启计量。当前高度决定下一个窗口长度，过去再大的
单次权重也不能抵扣这个窗口内应有的新访问。 -/
theorem miss_weight_window {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (b : ℕ) (hd : 7 ≤ d) (hu : shortcut^[b] x < 2^d) :
    ∃ t, b < t ∧ t ≤ b+345*d ∧ SectionExit (shortcut^[t] x) ∧ shortcut^[t] x % 9 = 4 := by
  classical
  have hh := miss_exitWeightSum (shortcut_pos_iterate hx b)
    ((hits_shortcut x b).mpr.mt hn) hd hu (345*d)
  by_contra! h
  have hzero : exitWeightSum (shortcut^[b] x) (345*d) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hl := mem_range.mp hi
    rw [← iterate_add_apply]
    apply Nat.eq_zero_of_not_pos
    rw [exitWeight_pos_iff]
    exact fun ⟨hz,hm⟩ => h (i+1+b) (by omega) (by omega) hz hm
  omega

theorem shortcut_binary_height {x d : ℕ} (hu : x < 2^d) (t : ℕ) :
    shortcut^[t] x < 2^(d+t) := by
  induction t with
  | zero => simpa using hu
  | succ t ih =>
    rw [iterate_succ_apply',← add_assoc,pow_succ]
    generalize shortcut^[t] x = u at ih ⊢
    unfold shortcut
    split <;> omega

/-- 固定起点的完整前缀中，每个几何窗口都有一次新的正权重访问。
这里按时刻去重；在周期上可能访问同一个数。 -/
theorem miss_weight_windows {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (r : ℕ) :
    ∃ t, d*346^r < d+t ∧ d+t ≤ d*346^(r+1) ∧
      SectionExit (shortcut^[t] x) ∧ shortcut^[t] x % 9 = 4 := by
  let b := d*346^r-d
  have hl : d ≤ d*346^r := Nat.le_mul_of_pos_right _ (by positivity)
  have he : d+b = d*346^r := by unfold b; omega
  obtain ⟨t,ht,ht',hz,hm⟩ := miss_weight_window hx hn b (by omega : 7 ≤ d+b)
    (shortcut_binary_height hu b)
  rw [pow_succ,← mul_assoc]
  exact ⟨t,by omega,by omega,hz,hm⟩

/-- 可直接以有限集合计数。每个新窗口贡献一个独立的时间下标。 -/
theorem miss_many_weight_visits {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (r : ℕ) :
    ∃ A : Finset ℕ, A.card = r ∧ ∀ t ∈ A, 0 < t ∧ d+t ≤ d*346^r ∧
      SectionExit (shortcut^[t] x) ∧ shortcut^[t] x % 9 = 4 := by
  classical
  induction r with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨A,hc,ha⟩ := ih
    obtain ⟨t,ht,ht',hz,hm⟩ := miss_weight_windows hx hn hd hu r
    have hf : t ∉ A := fun h => ht.not_ge (ha t h).2.1
    have hl : d ≤ d*346^r := Nat.le_mul_of_pos_right _ (by positivity)
    refine ⟨insert t A,by rw [card_insert_of_notMem hf,hc],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨by omega,ht',hz,hm⟩
    obtain ⟨hp,hb,he⟩ := ha i hi
    exact ⟨hp,by omega,he⟩

/-- 区别于加权和判据，窗口内只检查是否曾命中模九余四的真实出口。 -/
theorem hitsOne_iff_empty_weight_window {x d : ℕ} (hx : 0 < x) (hd : 7 ≤ d) (hu : x < 2^d) :
    HitsOne x ↔ ∃ r : ℕ, ∀ t : ℕ, d*346^r < d+t → d+t ≤ d*346^(r+1) →
      SectionExit (shortcut^[t] x) → shortcut^[t] x % 9 ≠ 4 := by
  constructor
  · intro h
    unfold HitsOne at h
    obtain ⟨k,_,_,hk,_⟩ := ordinary_first_hit_counts (Nat.find_spec h)
      (fun j hj => Nat.find_min h hj)
    refine ⟨d+k,?_⟩
    intro t ht _ hz
    have hl : d+k < d*346^(d+k) := calc
      _ < 2^(d+k) := Nat.lt_two_pow_self
      _ ≤ 346^(d+k) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
    rw [add_comm,iterate_add_apply,hk]
    rcases shortcut_phases j with hj|hj <;> omega
  rintro ⟨r,hr⟩
  by_contra hn
  obtain ⟨t,hl,hu',hz,hm⟩ := miss_weight_windows hx hn hd hu r
  exact hr t hl hu' hz hm

end FormalDerivativeCollatz.Coupling
