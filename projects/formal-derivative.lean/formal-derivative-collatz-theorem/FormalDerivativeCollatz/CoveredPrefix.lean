import FormalDerivativeCollatz.OddDistance

/-!
# 平移错位的区间覆盖

共同段的两个输入不同，故输入偏导的二幂分母迫使起点分离。
在跳过的区间内不对分支作任何假设，只记步数。
-/

namespace FormalDerivativeCollatz
set_option autoImplicit false

variable {x a : ℕ → ℕ} {d n b K U : ℕ}

/-- 从零开始的前缀由共同段隔开 K 个例外区间，区间长合计 U。
允许零长度段；覆盖长度按时间计，与每段内的错位数无关。 -/
inductive GapCover (a : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | first (t : ℕ) (hw : ∀ j < t, a j = a (d+j)) : GapCover a d t 0 0
  | next {s k u : ℕ} (prev : GapCover a d s k u) (v t : ℕ)
      (hw : ∀ j < t, a (s+v+j) = a (d+(s+v)+j)) :
      GapCover a d (s+v+t) (k+1) (u+v)

/-- 从起点到平移后窗口的总时间给出共同段长度的二进制上界。 -/
theorem gap_length_of_height
    (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    (hb : x 0 + 1 ≤ 2^b) {s t : ℕ} (hne : x s ≠ x (d+s))
    (hw : ∀ j < t, a (s+j) = a (d+s+j)) : t+1 ≤ s+d+b := by
  have h0 := odd_match_height (u := 0) (v := d) h ho s t
    (by simpa using hne) (by simpa using hw)
  have hd : 2^d * (max (x 0) (x d) + 1) ≤ 3^d * (x 0 + 1) := by
    rcases le_total (x 0) (x d) with hl | hl
    · rw [max_eq_right hl]
      exact shifted_orbit_envelope x a h ho d d le_rfl
    · rw [max_eq_left hl]
      exact shifted_orbit_envelope x a h ho d 0 (Nat.zero_le _)
  have hpow : (2:ℕ)^(d+(s+t+1)) ≤ 2^(2*(s+d)+b) := by
    calc
      _ = 2^d * 2^(s+t+1) := pow_add _ _ _
      _ ≤ 2^d * (3^s * (max (x 0) (x d)+1)) := Nat.mul_le_mul_left _ h0
      _ = 3^s * (2^d * (max (x 0) (x d)+1)) := by ac_rfl
      _ ≤ 3^s * (3^d * (x 0+1)) := Nat.mul_le_mul_left _ hd
      _ = 3^(s+d) * (x 0+1) := by rw [pow_add, mul_assoc]
      _ ≤ (2^2)^(s+d) * 2^b := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hb
      _ = _ := by rw [pow_add (2:ℕ) (2*(s+d)), pow_mul]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- 例外区间可任意长。未要求从一个起点得到整条无重复轨道。 -/
theorem GapCover.prefix_bound (hc : GapCover a d n K U)
    (h : ∀ j, 2 ^ a j * x (j+1) = 3*x j+1) (ho : ∀ j, Odd (x j))
    (hb : x 0 + 1 ≤ 2^b) (hne : ∀ s ≤ n, x s ≠ x (d+s)) :
    n+d+b+1 ≤ 2^(K+1) * (d+b+U) := by
  induction hc with
  | first t hw =>
    have ht := gap_length_of_height (s := 0) (d := d) (t := t) h ho hb
      (hne 0 (by omega)) (by simpa using hw)
    norm_num
    omega
  | @next s k u prev v t hw ih =>
    have hs := ih (fun i hi => hne i (by omega))
    have ht := gap_length_of_height h ho hb (hne (s+v) (by omega)) hw
    have hv : v ≤ 2^(k+1) * v := Nat.le_mul_of_pos_left v (Nat.two_pow_pos _)
    rw [pow_succ (2:ℕ) (k+1), Nat.mul_right_comm, ← Nat.add_assoc (d+b), Nat.mul_add]
    omega

end FormalDerivativeCollatz
