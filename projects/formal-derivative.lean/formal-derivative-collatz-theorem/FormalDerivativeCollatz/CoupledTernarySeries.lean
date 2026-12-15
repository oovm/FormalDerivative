import FormalDerivativeCollatz.CoupledTernaryFront

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 固定主轨道的奇输入时刻，再指定侧路的奇步数。 -/
abbrev FrontIndex (x : ℕ) := {t : ℕ // shortcut^[t] x % 2 = 1} × ℕ

/-- 在相同奇步数下只保留最短到达时间。 -/
noncomputable def frontTime {x : ℕ} (i : FrontIndex x) : ℕ :=
  arrivalTime (3*shortcut^[i.1.val] x+1) i.2

/-- 多余步数与最短记录共同唯一确定偏导记录，并且每个多余步数均可实现。 -/
noncomputable def frontEquiv (x : ℕ) : FrontIndex x × ℕ ≃ OrbitSpectrum x where
  toFun p := ⟨(p.1.1.val, frontTime p.1 + p.2, p.1.2), p.1.1.property,
    (arrivalTime_spec (z := 3*shortcut^[p.1.1.val] x+1) (by omega) p.1.2).extend
      (Nat.le_add_right _ _)⟩
  invFun p := ((⟨p.val.1, p.property.1⟩, p.val.2.2), p.val.2.1 -
    arrivalTime (3*shortcut^[p.val.1] x+1) p.val.2.2)
  left_inv := by
    rintro ⟨⟨t,b⟩,d⟩
    simp [frontTime]
  right_inv := by
    rintro ⟨⟨t,s,b⟩, ht, ha⟩
    have h : Arrival (3*shortcut^[t] x+1) s b := ha
    apply Subtype.ext
    simp only [frontTime, Nat.add_sub_of_le h.time_le]

noncomputable def frontWeight (x : ℕ) (q : ℝ) (i : FrontIndex x) : ℝ :=
  exp (q * (clockGain (frontTime i, i.2) - log 3 - gain x i.1.val))

theorem relativeClock_front (x : ℕ) (q : ℝ) (p : FrontIndex x × ℕ) :
    relativeClock x q (frontEquiv x p) =
      frontWeight x q p.1 * exp (-q * log 2) ^ p.2 := by
  simp only [relativeClock, frontEquiv, Equiv.coe_fn_mk, frontWeight, clockGain,
    Nat.cast_add, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

theorem front_summable_iff (x : ℕ) {q : ℝ} (hq : 0 < q) :
    Summable (relativeClock x q) ↔ Summable (frontWeight x q) := by
  rw [← (frontEquiv x).summable_iff]
  simp only [Function.comp_def, relativeClock_front]
  constructor
  · intro hs
    have inj : Injective (fun i : FrontIndex x => (i, (0:ℕ))) :=
      fun _ _ h => (Prod.mk.inj h).1
    simpa [Function.comp_def] using hs.comp_injective inj
  · intro hs
    have hr : exp (-q * log 2) < 1 := by
      rw [exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (log_pos (by norm_num))
    exact hs.mul_of_nonneg (summable_geometric_of_lt_one (exp_pos _).le hr)
      (fun _ => (exp_pos _).le) (fun _ => pow_nonneg (exp_pos _).le _)

theorem front_iff_escape {x : ℕ} (hx : 0 < x) {q : ℝ} (hq : 0 < q)
    (hb : 31 < exp (q * log 32)) :
    Summable (frontWeight x q) ↔ Injective (fun t : ℕ => shortcut^[t] x) :=
  (front_summable_iff x hq).symm.trans (orbit_spectrum_iff hx hq.le hb)

end FormalDerivativeCollatz.Coupling
