import FormalDerivativeParity.Problems.PolynomialGoldbachLocal
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# 二元域相邻次数的首项读数

归一化对数导子在无穷远的首项满足乘法加性。固定和方程的低端
少一次，取首项后只留下目标与高端的等式。先扣掉次数方向，
再将剩下的读数与真实双不可约位置上的函数逐一对应。
-/

namespace FormalDerivativeParity.F2Leading

open Polynomial

noncomputable section

local notation "K" => ZMod 2
local notation "R" => (ZMod 2)[X]

/-- The stored coordinates. All other entries of a reading are extended by zero. -/
def Recorded {k : Type*} [Field k] (H : k[X]) (m : ℕ) (F : k[X]) : Prop :=
  (F.Monic ∧ F.natDegree ≤ m) ∨ F = H ∨
    ∃ P : k[X], P.Monic ∧ P.natDegree = m ∧ F = H - P

/-- Removing the degree direction means setting the reading at X to zero.
The product and fixed-sum equations use no prescribed successful position. -/
def residual (H : R) (m : ℕ) : Submodule K (R → K) where
  carrier := {w | w X = 0 ∧
    (∀ F, ¬ Recorded H m F → w F = 0) ∧
    (∀ A B : R, A.Monic → B.Monic → (A * B).natDegree ≤ m + 1 →
      w (A * B) = w A + w B) ∧
    (∀ P : R, P.Monic → P.natDegree = m →
      (¬ Irreducible P ∨ ¬ Irreducible (H - P)) → w (H - P) = w H)}
  zero_mem' := by refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro f g ⟨fx, fo, fm, fr⟩ ⟨gx, go, gm, gr⟩
    refine ⟨by simp [fx, gx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h, go F h]
    · intro A B a b d
      simp only [Pi.add_apply, fm A B a b d, gm A B a b d]
      ac_rfl
    · intro P p d h
      simp [fr P p d h, gr P p d h]
  smul_mem' := by
    rintro c f ⟨fx, fo, fm, fr⟩
    refine ⟨by simp [fx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h]
    · intro A B a b d
      simp [fm A B a b d, mul_add]
    · intro P p d h
      simp [fr P p d h]

/-- One coordinate for each actual high endpoint, with its original partner. -/
def Good {k : Type*} [Field k] (H : k[X]) (m : ℕ) (Q : k[X]) : Prop :=
  Q.Monic ∧ Q.natDegree = m + 1 ∧ Irreducible Q ∧
    (H - Q).Monic ∧ (H - Q).natDegree = m ∧ Irreducible (H - Q)

section Alignment

variable {k : Type*} [Field k] {H : k[X]} {m : ℕ}

theorem product_not_irred {A B : k[X]} (a : A.Monic) (b : B.Monic)
    (da : 0 < A.natDegree) (db : 0 < B.natDegree) : ¬ Irreducible (A * B) := by
  intro h
  exact ((a.mul b).irreducible_iff_natDegree.mp h).2 A B a b rfl |>.elim
    (by omega) (by omega)

/-- The coefficient immediately below the leading one picks a unique linear factor. -/
theorem alignAt (hH : H.Monic) (dH : H.natDegree = m + 1)
    {A : k[X]} (hA : A.Monic) (dA : A.natDegree = m) :
    let a := H.coeff m - (X * A).coeff m - 1
    (H - (X + C a) * A).Monic ∧ (H - (X + C a) * A).natDegree = m := by
  let a := H.coeff m - (X * A).coeff m - 1
  let Q := (X + C a) * A
  have hQ : Q.Monic := (monic_X_add_C a).mul hA
  have dQ : Q.natDegree = m + 1 := by
    unfold Q
    rw [natDegree_mul (monic_X_add_C a).ne_zero hA.ne_zero,
      natDegree_X_add_C, dA, add_comm]
  have upper : (H - Q).natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub]
    by_cases he : i = m + 1
    · rw [he, ← dH, hH.coeff_natDegree, dH, ← dQ, hQ.coeff_natDegree, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have at_m : (H - Q).coeff m = 1 := by
    have hc : A.coeff m = 1 := dA ▸ hA.coeff_natDegree
    rw [coeff_sub, show Q = X * A + C a * A from add_mul _ _ _, coeff_add,
      coeff_C_mul, hc, mul_one]
    dsimp [a]
    ring
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one m upper at_m,
    natDegree_eq_of_le_of_coeff_ne_zero upper (by rw [at_m]; exact one_ne_zero)⟩

theorem align (hH : H.Monic) (dH : H.natDegree = m + 1)
    {A : k[X]} (hA : A.Monic) (dA : A.natDegree = m) :
    ∃ a : k, (H - (X + C a) * A).Monic ∧ (H - (X + C a) * A).natDegree = m :=
  ⟨_, alignAt hH dH hA dA⟩

end Alignment

variable {H : R} {m : ℕ}

private theorem low_zero (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) {w : R → K} (hw : w ∈ residual H m) :
    w H = 0 ∧ ∀ A : R, A.Monic → A.natDegree ≤ m → w A = 0 := by
  obtain ⟨wx, _, prod, rel⟩ := hw
  have root : X + C (1 : K) ∣ H := by
    have h : X - C (1 : K) ∣ H :=
      dvd_iff_isRoot.mpr ((f2_locallyAdmissible_iff H).mp hlocal 1)
    rwa [sub_eq_add_neg, ← map_neg, show -(1 : K) = 1 by decide] at h
  obtain ⟨U, hU⟩ := root
  have mu : U.Monic := (monic_X_add_C _).of_mul_monic_left (hU ▸ hH)
  have du : U.natDegree = m := by
    rw [hU, natDegree_mul (monic_X_add_C _).ne_zero mu.ne_zero, natDegree_X_add_C] at dH
    omega
  have ux : H - U = X * U := by rw [hU, C_1]; ring
  have hx : w (X + C 1) = 0 := by
    have hr := rel U mu du (Or.inr (by
      rw [ux]
      exact product_not_irred monic_X mu (by simp) (by omega)))
    rw [ux, prod X U monic_X mu (by rw [natDegree_mul X_ne_zero mu.ne_zero, natDegree_X]; omega),
        wx, zero_add] at hr
    have eq := prod (X + C 1) U (monic_X_add_C _) mu (by rw [← hU, dH])
    rw [← hU, ← hr] at eq
    exact add_right_cancel (eq.symm.trans (zero_add _).symm)
  have linear (a : K) : w (X + C a) = 0 := by
    rcases (show ∀ v : K, v = 0 ∨ v = 1 by decide) a with rfl | rfl
    · simpa using wx
    · exact hx
  have top (A : R) (ha : A.Monic) (da : A.natDegree = m) : w A = w H := by
    obtain ⟨a, hp, dp⟩ := align hH dH ha da
    have hr := rel _ hp dp (Or.inr (by
      rw [sub_sub_cancel]
      exact product_not_irred (monic_X_add_C _) ha (by simp) (by omega)))
    rw [sub_sub_cancel, prod _ _ (monic_X_add_C _) ha (by
      rw [natDegree_mul (monic_X_add_C _).ne_zero ha.ne_zero, natDegree_X_add_C]; omega),
      linear, zero_add] at hr
    exact hr
  have powers (j : ℕ) (hj : j ≤ m) : w (X ^ j) = 0 := by
    induction j with
    | zero =>
      have eq := prod 1 1 monic_one monic_one (by simp)
      rw [one_mul] at eq
      simpa using eq
    | succ j ih =>
      rw [pow_succ, prod _ _ (monic_X_pow j) monic_X (by
        rw [← pow_succ, natDegree_X_pow]; omega), ih (by omega), wx, add_zero]
  have wh : w H = 0 :=
    (top _ (monic_X_pow m) (natDegree_X_pow m)).symm.trans (powers m le_rfl)
  refine ⟨wh, ?_⟩
  intro A ha da
  have deg : (X ^ (m - A.natDegree) * A).natDegree = m := by
    rw [natDegree_mul (monic_X_pow _).ne_zero ha.ne_zero, natDegree_X_pow]; omega
  have eq := top _ ((monic_X_pow _).mul ha) deg
  rwa [prod _ _ (monic_X_pow _) ha (by omega), powers _ (by omega), zero_add, wh] at eq

private theorem supported (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) {w : R → K} (hw : w ∈ residual H m)
    (F : R) (hn : ¬ Good H m F) : w F = 0 := by
  obtain ⟨wh, low⟩ := low_zero hH dH hm hlocal hw
  obtain ⟨_, outside, _, rel⟩ := hw
  by_cases recF : Recorded H m F
  · rcases recF with ⟨mf, df⟩ | rfl | ⟨P, mp, dp, rfl⟩
    · exact low _ mf df
    · exact wh
    have lt : P.natDegree < H.natDegree := by omega
    have mq : (H - P).Monic := hH.sub_of_left (by
      rw [degree_eq_natDegree mp.ne_zero, degree_eq_natDegree hH.ne_zero]
      exact WithBot.coe_lt_coe.mpr lt)
    have dq : (H - P).natDegree = m + 1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt lt, dH]
    by_cases ip : Irreducible P
    · have nq : ¬ Irreducible (H - P) := by
        intro iq
        exact hn ⟨mq, dq, iq, by rwa [sub_sub_cancel], by rwa [sub_sub_cancel],
          by rwa [sub_sub_cancel]⟩
      exact (rel P mp dp (Or.inr nq)).trans wh
    · exact (rel P mp dp (Or.inl ip)).trans wh
  · exact outside _ recF

private theorem of_supported (hm : 1 ≤ m) {w : R → K}
    (hw : ∀ Q, ¬ Good H m Q → w Q = 0) : w ∈ residual H m := by
  have short (A : R) (h : A.natDegree ≤ m) : w A = 0 := by
    apply hw
    intro good
    have := good.2.1
    omega
  refine ⟨short _ (by rw [natDegree_X]; omega), ?_, ?_, ?_⟩
  · intro Q h
    apply hw
    rintro ⟨_, _, _, hp, dp, _⟩
    exact h (Or.inr (Or.inr ⟨H - Q, hp, dp, (sub_sub_cancel _ _).symm⟩))
  · intro A B ma mb deg
    by_cases da : A.natDegree = 0
    · rw [short A (by omega), eq_one_of_monic_natDegree_zero ma da, one_mul, zero_add]
    by_cases db : B.natDegree = 0
    · rw [short B (by omega), eq_one_of_monic_natDegree_zero mb db, mul_one, add_zero]
    rw [natDegree_mul ma.ne_zero mb.ne_zero] at deg
    rw [short A (by omega), short B (by omega), add_zero]
    exact hw _ (fun h => product_not_irred ma mb (by omega) (by omega) h.2.2.1)
  · intro P _ _ bad
    have h0 : w H = 0 := hw _ (by
      intro good
      have h := good.2.2.2.2.1
      rw [sub_self, natDegree_zero] at h
      omega)
    rw [h0]
    apply hw
    intro good
    have ip := good.2.2.2.2.2
    rw [sub_sub_cancel] at ip
    exact bad.elim (fun h => h ip) (fun h => h good.2.2.1)

/-- Restriction to actual solutions is a linear equivalence. Its inverse extends by zero. -/
def restrictEquiv (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) :
    residual H m ≃ₗ[K] ({Q // Good H m Q} → K) := by
  classical
  exact
    { toFun := fun w Q => w.val Q.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      invFun := fun f => ⟨fun Q => if h : Good H m Q then f ⟨Q, h⟩ else 0,
        of_supported hm (by intro Q h; simp [h])⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext Q
        by_cases h : Good H m Q
        · simp [h]
        · simp [h, supported hH dH hm hlocal w.property Q h]
      right_inv := by
        intro f
        funext Q
        simp [Q.property] }

instance goodFinite {k : Type*} [Field k] [Finite k] (H : k[X]) (m : ℕ) : Finite {Q // Good H m Q} := by
  let _ := Fintype.ofFinite k
  exact Finite.of_injective
    (fun q => (⟨q.val, q.property.1, q.property.2.1⟩ :
      {Q : k[X] // Q.Monic ∧ Q.natDegree = m + 1}))
    (fun _ _ e => Subtype.ext (congrArg
      (fun r : {Q : k[X] // Q.Monic ∧ Q.natDegree = m + 1} => r.val) e))

/-- Dimension after subtracting the ordinary degree direction. -/
theorem finrank_residual (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) :
    Module.finrank K (residual H m) = Nat.card {Q // Good H m Q} := by
  let _ := Fintype.ofFinite {Q // Good H m Q}
  rw [(restrictEquiv hH dH hm hlocal).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- A nonzero residual reading is exactly a representation of the prescribed target. -/
theorem exists_iff (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) :
    HasGoldbachAtDegree H m ↔ ∃ w : residual H m, w ≠ 0 := by
  constructor
  · rintro ⟨_, P, mp, dp, ip, mq, dq, iq⟩
    have g : Good H m (H - P) := ⟨mq, dq.trans dH, iq,
      by rwa [sub_sub_cancel], by rwa [sub_sub_cancel], by rwa [sub_sub_cancel]⟩
    let e := restrictEquiv hH dH hm hlocal
    refine ⟨e.symm (fun _ => 1), ?_⟩
    intro h
    have z := congrArg e h
    rw [e.apply_symm_apply, map_zero] at z
    exact one_ne_zero (congrFun z ⟨_, g⟩)
  · rintro ⟨w, hw⟩
    by_contra none
    apply hw
    apply Subtype.ext
    funext Q
    apply supported hH dH hm hlocal w.property Q
    rintro ⟨mq, dq, iq, mp, dp, ip⟩
    apply none
    refine ⟨by omega, H - Q, mp, dp, ip, ?_⟩
    rw [sub_sub_cancel]
    exact ⟨mq, dq.trans dH.symm, iq⟩

/-- Remove the coefficient of the usual derivative. -/
def removeDegree : (R → K) →ₗ[K] (R → K) where
  toFun w F := w F - (F.natDegree : K) * w X
  map_add' := by intros; funext F; simp; ring
  map_smul' := by intros; funext F; simp; ring

/-- Outside the recorded coordinates a full reading is extended by the degree direction. -/
def readings (H : R) (m : ℕ) : Submodule K (R → K) :=
  (residual H m).comap removeDegree

/-- The full space is defined by the original leading equations, before normalization. -/
theorem mem_readings_iff (dH : H.natDegree = m + 1) (w : R → K) :
    w ∈ readings H m ↔
    (∀ F, ¬ Recorded H m F → w F = (F.natDegree : K) * w X) ∧
    (∀ A B : R, A.Monic → B.Monic → (A * B).natDegree ≤ m + 1 →
      w (A * B) = w A + w B) ∧
    (∀ P : R, P.Monic → P.natDegree = m →
      (¬ Irreducible P ∨ ¬ Irreducible (H - P)) → w (H - P) = w H) := by
  have mul (A B : R) (ma : A.Monic) (mb : B.Monic) :
      removeDegree w (A * B) = removeDegree w A + removeDegree w B ↔
      w (A * B) = w A + w B := by
    simp only [removeDegree, LinearMap.coe_mk, AddHom.coe_mk, natDegree_mul ma.ne_zero mb.ne_zero,
      Nat.cast_add, add_mul]
    rw [sub_add_sub_comm, sub_left_inj]
  have sum (P : R) (dp : P.natDegree = m) :
      removeDegree w (H - P) = removeDegree w H ↔ w (H - P) = w H := by
    have e : (H - P).natDegree = H.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
    simp [removeDegree, e]
  constructor
  · rintro ⟨_, ho, hm, hs⟩
    exact ⟨fun F h => sub_eq_zero.mp (ho F h),
      fun A B a b d => (mul A B a b).mp (hm A B a b d),
      fun P p d h => (sum P d).mp (hs P p d h)⟩
  · rintro ⟨ho, hm, hs⟩
    exact ⟨by simp [removeDegree], fun F h => sub_eq_zero.mpr (ho F h),
      fun A B a b d => (mul A B a b).mpr (hm A B a b d),
      fun P p d h => (sum P d).mpr (hs P p d h)⟩

/-- Separate the degree direction, recovering it by evaluation at X. -/
def splitDegree (H : R) (m : ℕ) : readings H m ≃ₗ[K] K × residual H m where
  toFun w := (w.val X, ⟨removeDegree w.val, w.property⟩)
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  invFun u := ⟨fun F => u.2.val F + (F.natDegree : K) * u.1, by
    change removeDegree _ ∈ residual H m
    have hx : u.2.val X = 0 := u.2.property.1
    convert u.2.property using 1
    funext F
    simp [removeDegree, hx]⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext F
    simp [removeDegree]
  right_inv := by
    intro u
    have hx : u.2.val X = 0 := u.2.property.1
    apply Prod.ext
    · simp [hx]
    · apply Subtype.ext
      funext F
      simp [removeDegree, hx]

/-- Every actual pair contributes one independent leading coordinate in addition to degree. -/
theorem finrank_readings (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) :
    Module.finrank K (readings H m) = 1 + Nat.card {Q // Good H m Q} := by
  let _ := Fintype.ofFinite {Q // Good H m Q}
  let e := (splitDegree H m).trans
    ((LinearEquiv.refl K K).prodCongr (restrictEquiv hH dH hm hlocal))
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Nat.card_eq_fintype_card]

end

end FormalDerivativeParity.F2Leading
