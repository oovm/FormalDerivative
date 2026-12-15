import FormalDerivativeCollatz.CoupledExitPrefix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1600000

/-- 在任意截断点取最后一次偶步。在它之后尚未结算的全奇尾段，
长度由那个时刻的真实高度控制，包含从头全奇和空尾段两种情况。 -/
theorem unfinished_odd_tail (x n : ℕ) :
    ∃ p k : ℕ, n = p+k ∧ (p = 0 ∨ ∃ i, p = i+1 ∧ shortcut^[i] x % 2 = 0) ∧
      2^k ∣ shortcut^[p] x+1 := by
  induction n with
  | zero => exact ⟨0,0,rfl,Or.inl rfl,by simp⟩
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[n] x) with he|he
    · exact ⟨n+1,0,rfl,Or.inr ⟨n,rfl,he⟩,by simp⟩
    obtain ⟨p,k,hr,hp,w,hw⟩ := ih
    have hs := (shifted_odd_run k hw).1
    rw [← iterate_add_apply,add_comm k p,← hr] at hs
    have hm : (3^k*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero (show w%2 = 0 by omega)
    exact ⟨p,k+1,by omega,hp,u,by rw [hw,hu,pow_succ,mul_assoc]⟩

theorem exitWeightSum_mono (x : ℕ) : Monotone (exitWeightSum x) := by
  intro m n h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [exitWeightSum_split]
  exact Nat.le_add_right _ _

/-- 对一个固定未归正整数，所有观察时长同时满足此式。只计三进阶
至少二的实际出口，末端可以仍在任意长的奇步串中。 -/
theorem miss_exitWeightSum {x d : ℕ} (hx : 0 < x) (hn : ¬HitsOne x)
    (hd : 7 ≤ d) (hu : x < 2^d) (n : ℕ) :
    n < 345*d+43*exitWeightSum x n := by
  obtain ⟨p,k,hr,hp,hk⟩ := unfinished_odd_tail x n
  have hf (i : ℕ) : 64 ≤ shortcut^[i] x :=
    le_of_not_gt fun h => hn ((hits_shortcut x i).mpr (small_hits (shortcut_pos_iterate hx i) h))
  let K := 3*d+exitWeightSum x n
  have hb : 2^p * (shortcut^[p] x)^216 ≤ 2^(43*K) * x^216 := by
    rcases hp with rfl|⟨i,rfl,he⟩
    · simp only [pow_zero,one_mul,iterate_zero_apply]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hf' := HistoryStart.even_prefix (x := x) (d := d) (Or.inr ⟨hd,hu⟩) hx i he
    have hle := exitWeightSum_mono x (show i+1 ≤ n by omega)
    exact (weighted_height_bound (K := K) hx (by omega) (fun i _ => hf i)
      (by unfold K; omega)).le
  have ha : 2^k ≤ (shortcut^[p] x)^216 := by
    have hl := hf p
    have hc : shortcut^[p] x+1 ≤ (shortcut^[p] x)^2 := by nlinarith
    exact (Nat.le_of_dvd (by omega) hk).trans
      (hc.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hs : 2^n < 2^(43*K+d*216) := by
    calc
      _ = 2^p*2^k := by rw [hr,pow_add]
      _ ≤ 2^p*(shortcut^[p] x)^216 := Nat.mul_le_mul_left _ ha
      _ ≤ 2^(43*K)*x^216 := hb
      _ < 2^(43*K)*(2^d)^216 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide)) (by positivity)
      _ = _ := by rw [pow_add 2 (43*K),pow_mul 2 d 216]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs
  unfold K at this
  omega

/-- 一旦到一，平凡周期不再增加出口权重。 -/
theorem hits_exitWeightSum_constant {x : ℕ} (hx : HitsOne x) :
    ∃ k, ∀ n, exitWeightSum x (k+n) = exitWeightSum x k := by
  classical
  unfold HitsOne at hx
  obtain ⟨k,_,_,hk,_⟩ := ordinary_first_hit_counts (Nat.find_spec hx)
    (fun j hj => Nat.find_min hx hj)
  refine ⟨k,fun n => ?_⟩
  rw [exitWeightSum_split,hk]
  suffices h : exitWeightSum 1 n = 0 by rw [h,add_zero]
  apply sum_eq_zero
  intro i _
  have hv : ¬SectionExit (shortcut^[i+1] 1) := by
    intro ho
    rcases shortcut_phases (i+1) with he|he <;>
      have := ho.small (by omega) <;> omega
  simp only [exitWeight,hv,ite_false]

/-- 对固定起点，命中一等价于存在一个时长，使累计权重未越过直线。
只在存在性方向使用未归假设的逆否，不给这个时长预设截止日期。 -/
theorem hitsOne_iff_exitWeightSum {x d : ℕ} (hx : 0 < x) (hd : 7 ≤ d) (hu : x < 2^d) :
    HitsOne x ↔ ∃ n, 345*d+43*exitWeightSum x n ≤ n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hits_exitWeightSum_constant h
    refine ⟨k+(345*d+43*exitWeightSum x k),?_⟩
    rw [hk]
    omega
  rintro ⟨n,hl⟩
  by_contra hn
  exact (miss_exitWeightSum hx hn hd hu n).not_ge hl

theorem integerCollatz_iff_exitWeightSum :
    IntegerCollatz ↔ ∀ x d : ℕ, 0 < x → 7 ≤ d → x < 2^d →
      ∃ n, 345*d+43*exitWeightSum x n ≤ n := by
  constructor
  · exact fun h x d hx hd hu => (hitsOne_iff_exitWeightSum hx hd hu).mp (h x hx)
  intro h x hx
  have hu : x < 2^(x+7) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (hitsOne_iff_exitWeightSum hx (by omega) hu).mpr (h x _ hx (by omega) hu)

end FormalDerivativeCollatz.Coupling
