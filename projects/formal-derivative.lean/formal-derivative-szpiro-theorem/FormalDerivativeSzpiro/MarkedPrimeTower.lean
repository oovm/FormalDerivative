import FormalDerivativeSzpiro.MarkedPrimeDepth

/-! Along one p-power orbit a place above p can have at most one
exceptional jump. The later depth is affine with slope ord_P(p). -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def towerDepth (P : Place K) (x : K) (p k : ℕ) : ℤ :=
  ord P (x^(p^k : ℕ) - 1)

variable {P : Place K} {x : K} {p : ℕ}

theorem tower_depth_step (hp : p.Prime) (hh : 0 < logHeight₁ x)
    {k : ℕ} (ht : 0 < towerDepth P x p k) :
    let t := towerDepth P x p k
    let e := ord P (p:K)
    let u := towerDepth P x p (k+1)
    min (e+t) ((p:ℤ)*t) ≤ u ∧ (e+t ≠ (p:ℤ)*t → u = min (e+t) ((p:ℤ)*t)) := by
  have h1 := positive_height_power_ne_one hh (pow_pos hp.pos (k+1))
  rw [pow_succ,pow_mul] at h1
  unfold towerDepth at *
  rw [pow_succ,pow_mul]
  exact prime_step_depth P hp h1 ht

theorem tower_depth_growth (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1)) (k : ℕ) :
    ord P (x-1) + k ≤ towerDepth P x p k ∧ towerDepth P x p k < towerDepth P x p (k+1) := by
  induction k with
  | zero =>
    have ht : towerDepth P x p 0 = ord P (x-1) := by simp [towerDepth]
    have hpos : 0 < towerDepth P x p 0 := ht.symm ▸ h0
    have hmul := mul_lt_mul_of_pos_right (show (1:ℤ) < p by exact_mod_cast hp.one_lt) hpos
    rw [one_mul] at hmul
    exact ⟨by simp [ht], (lt_min (by omega) hmul).trans_le (tower_depth_step hp hh hpos).1⟩
  | succ k ih =>
    have ht : 0 < towerDepth P x p (k+1) := by omega
    have hmul := mul_lt_mul_of_pos_right (show (1:ℤ) < p by exact_mod_cast hp.one_lt) ht
    rw [one_mul] at hmul
    exact ⟨by omega, (lt_min (by omega) hmul).trans_le (tower_depth_step hp hh ht).1⟩

theorem tower_exception_unique (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1)) :
    Set.Subsingleton {k : ℕ | min (ord P (p:K) + towerDepth P x p k)
      ((p:ℤ)*towerDepth P x p k) < towerDepth P x p (k+1)} := by
  have hmono : StrictMono (towerDepth P x p) :=
    strictMono_nat_of_lt_succ fun k => (tower_depth_growth hp he hh h0 k).2
  have hcrit (k : ℕ) (hk : min (ord P (p:K)+towerDepth P x p k)
      ((p:ℤ)*towerDepth P x p k) < towerDepth P x p (k+1)) :
      ((p:ℤ)-1)*towerDepth P x p k = ord P (p:K) := by
    have hlow := (tower_depth_growth hp he hh h0 k).1
    have ht : 0 < towerDepth P x p k := by omega
    have heq : ord P (p:K)+towerDepth P x p k = (p:ℤ)*towerDepth P x p k := by
      by_contra h
      exact hk.ne ((tower_depth_step hp hh ht).2 h).symm
    rw [sub_mul,one_mul,← heq]
    ring
  intro i hi j hj
  have hn : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  exact hmono.injective (mul_left_cancel₀ (sub_ne_zero.mpr hn.ne')
    ((hcrit i hi).trans (hcrit j hj).symm))

theorem tower_linear_tail (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1)) {k : ℕ}
    (hk : ord P (p:K) < ((p:ℤ)-1)*towerDepth P x p k) (j : ℕ) :
    towerDepth P x p (k+j) = towerDepth P x p k + j*ord P (p:K) := by
  have hmono : StrictMono (towerDepth P x p) :=
    strictMono_nat_of_lt_succ fun n => (tower_depth_growth hp he hh h0 n).2
  have hp1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := hmono.monotone (Nat.le_add_right k j)
    have ht := (tower_depth_growth hp he hh h0 (k+j)).1
    have hpos : 0 < towerDepth P x p (k+j) := by omega
    have hs := hk.trans_le (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hp1.le))
    rw [sub_mul,one_mul] at hs
    have hlt := lt_sub_iff_add_lt.mp hs
    rw [← Nat.add_assoc,(tower_depth_step hp hh hpos).2 hlt.ne,min_eq_left hlt.le,ih,Nat.cast_succ]
    ring

end FormalDerivative.Szpiro.FieldProfile.Line
