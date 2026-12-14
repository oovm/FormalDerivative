import FormalDerivativeParity.Problems.FrobeniusRational

/-!
# 三元域上局部容许却无相邻次数表示的四次目标

在三个有理点同时取 -1 时，若两端不可约，两端取值只能全为 1。
首一三次低端因而唯一。下面的目标使它的原搭档恰为一个平方。
-/

namespace FormalDerivativeParity.TernaryQuarticFailure

open Polynomial

noncomputable section

local notation "k" => ZMod 3
local notation "R" => (ZMod 3)[X]

def low : R := X ^ 3 - X + 1
def quad (a : k) : R := (X + C a) ^ 2 + 1
def target (a : k) : R := quad a ^ 2 + low

private theorem low_shape : low.Monic ∧ low.natDegree = 3 := by
  have x : (X ^ 3 - X : R).Monic :=
    (monic_X_pow _).sub_of_left (by rw [degree_X, degree_X_pow]; norm_num)
  have dx : (X ^ 3 - X : R).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  unfold low
  exact ⟨x.add_of_left (by rw [degree_one, degree_eq_natDegree x.ne_zero, dx]; norm_num),
    (natDegree_add_eq_left_of_natDegree_lt (by rw [dx, natDegree_one]; decide)).trans dx⟩

private theorem quad_shape (a : k) : (quad a).Monic ∧ (quad a).natDegree = 2 := by
  have mq := (monic_X_add_C a).pow 2
  have dq : ((X + C a) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  unfold quad
  exact ⟨mq.add_of_left (by rw [degree_one, degree_eq_natDegree mq.ne_zero, dq]; norm_num),
    (natDegree_add_eq_left_of_natDegree_lt (by rw [dq, natDegree_one]; decide)).trans dq⟩

theorem shape (a : k) : (target a).Monic ∧ (target a).natDegree = 4 := by
  have mq := (quad_shape a).1.pow 2
  have dq : (quad a ^ 2).natDegree = 4 := by rw [natDegree_pow, (quad_shape a).2]
  unfold target
  exact ⟨mq.add_of_left (by
    rw [degree_eq_natDegree low_shape.1.ne_zero, degree_eq_natDegree mq.ne_zero,
      low_shape.2, dq]; norm_num),
    (natDegree_add_eq_left_of_natDegree_lt (by rw [dq, low_shape.2]; decide)).trans dq⟩

theorem locally_admissible (a : k) : GoldbachLocallyAdmissible (target a) :=
  locallyAdmissible_of_third_element _ (c := 2) (by decide) (by decide)

theorem eval_target (a x : k) : (target a).eval x = -1 := by
  have sq : ∀ z : k, (z ^ 2 + 1) ^ 2 = 1 := by decide
  simp only [target, low, quad, eval_add, eval_sub, eval_X, eval_C, eval_pow,
    eval_one, ZMod.pow_card, sq, sub_self, zero_add]
  decide

/-- The three evaluation constraints uniquely identify the short endpoint. -/
theorem forced_low {H P : R} (values : ∀ x : k, H.eval x = -1)
    (mp : P.Monic) (dp : P.natDegree = 3) (ip : Irreducible P)
    (dq : (H - P).natDegree = 4) (iq : Irreducible (H - P)) : P = low := by
  have vp (x : k) : P.eval x = 1 := by
    have p : P.eval x ≠ 0 := ip.not_isRoot_of_natDegree_ne_one (by omega)
    have q : (H - P).eval x ≠ 0 := iq.not_isRoot_of_natDegree_ne_one (by omega)
    rw [eval_sub, values] at q
    exact (show ∀ z : k, z ≠ 0 → -1 - z ≠ 0 → z = 1 by decide) _ p q
  apply sub_eq_zero.mp
  by_contra ne
  have lt := degree_sub_lt_left (p := P) (q := low)
    (by rw [degree_eq_natDegree mp.ne_zero, degree_eq_natDegree low_shape.1.ne_zero,
      dp, low_shape.2]) mp.ne_zero (mp.trans low_shape.1.symm)
  rw [degree_eq_natDegree mp.ne_zero, dp] at lt
  apply ne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := k))
  · intro x
    simp [low, vp, ZMod.pow_card]
  · rw [ZMod.card]
    exact (natDegree_lt_iff_degree_lt ne).mpr lt

theorem no_pair (a : k) : ¬ HasGoldbachAtDegree (target a) 3 := by
  rintro ⟨_, P, mp, dp, ip, _, dq, iq⟩
  have eq := forced_low (eval_target a) mp dp ip (dq.trans (shape a).2) iq
  rw [eq, target, add_sub_cancel_right, sq] at iq
  obtain ⟨mq, dq⟩ := quad_shape a
  exact F2Leading.product_not_irred mq mq (by omega) (by omega) iq

theorem exactly_one_direction (a : k) :
    Module.finrank (RatFunc k) (F2Rational.readings (target a) 3) = 1 := by
  obtain ⟨mh, dh⟩ := shape a
  have up := mt (FrobeniusRational.hasGoldbach_iff_extra 3 mh (m := 3) dh le_rfl).mpr (no_pair a)
  rw [FrobeniusRational.finrank_readings 3 mh dh le_rfl] at up ⊢
  omega

theorem threshold_ge_five {N : ℕ} (good : ∀ H : R, H.Monic → N ≤ H.natDegree →
    GoldbachLocallyAdmissible H → HasGoldbachAtDegree H (H.natDegree - 1)) : 5 ≤ N := by
  by_contra! bad
  obtain ⟨mh, dh⟩ := shape 0
  have pair := good _ mh (by omega) (locally_admissible 0)
  rw [dh] at pair
  exact no_pair 0 pair

end

end FormalDerivativeParity.TernaryQuarticFailure
