import FormalDerivativeParity.Problems.F2AdjacentCount

/-!
# 二元域固定和上的有理函数值乘法导子

低端的读数张成有限的二元向量空间。扣去普通导数之后，可约高端的
固定和方程使它在乘 X 下封闭，因而只能为零。这里不假设一般加法性。
-/

namespace FormalDerivativeParity.F2Rational

open Polynomial F2Leading

noncomputable section

section General

variable {k : Type*} [Field k]
local notation "R" => k[X]
local notation "K" => RatFunc k
local notation "ι" => algebraMap R K

/-- A finite space cannot contain the X-orbit of a nonzero rational function. -/
theorem stable_zero [Finite k] {I : Type*} [Finite I] (f : I → K)
    (step : ∀ i, ι X * f i ∈ Submodule.span k (Set.range f)) (i : I) : f i = 0 := by
  let V := Submodule.span k (Set.range f)
  have : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range f)
  have : Finite V := Module.finite_of_finite k
  have stable (x : K) (hx : x ∈ V) : ι X * x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact step j
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add]; exact V.add_mem ihx ihy
    | smul a x _ ih => rw [mul_smul_comm]; exact V.smul_mem a ih
  have orbit (n : ℕ) : ι (X ^ n) * f i ∈ V := by
    induction n with
    | zero => simpa using (show f i ∈ V from Submodule.subset_span ⟨i, rfl⟩)
    | succ n ih => rw [pow_succ', map_mul, mul_assoc]; exact stable _ ih
  by_contra hn
  apply (Infinite.not_finite (α := ℕ))
  apply Finite.of_injective (fun n : ℕ => (⟨_, orbit n⟩ : V))
  intro a b e
  have eq : ι (X ^ a) * f i = ι (X ^ b) * f i := congrArg Subtype.val e
  have hp := IsFractionRing.injective R K (mul_right_cancel₀ hn eq)
  simpa using congrArg Polynomial.natDegree hp

/-- Read only the specified products and sums; unrecorded coordinates carry no data. -/
def residual (H : R) (m : ℕ) : Submodule K (R → K) where
  carrier := {D | D X = 0 ∧
    (∀ F, ¬ Recorded H m F → D F = 0) ∧
    (∀ A B : R, A.Monic → B.Monic → Recorded H m (A * B) →
      D (A * B) = ι A * D B + ι B * D A) ∧
    (∀ P : R, P.Monic → P.natDegree = m →
      (¬ Irreducible P ∨ ¬ Irreducible (H - P)) → D (H - P) = D H - D P)}
  zero_mem' := by refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro f g ⟨fx, fo, fm, fr⟩ ⟨gx, go, gm, gr⟩
    refine ⟨by simp [fx, gx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h, go F h]
    · intro A B a b d
      simp only [Pi.add_apply, fm A B a b d, gm A B a b d]; ring
    · intro P p d h
      simp only [Pi.add_apply, fr P p d h, gr P p d h]; ring
  smul_mem' := by
    rintro c f ⟨fx, fo, fm, fr⟩
    refine ⟨by simp [fx], ?_, ?_, ?_⟩
    · intro F h
      simp [fo F h]
    · intro A B a b d
      simp [fm A B a b d]; ring
    · intro P p d h
      simp [fr P p d h, mul_sub]

variable {H : k[X]} {m : ℕ} {D : k[X] → RatFunc k}

private theorem embed_ne {A : R} (ha : A.Monic) : ι A ≠ 0 :=
  fun e => ha.ne_zero (IsFractionRing.injective R K (e.trans (map_zero ι).symm))

theorem powers (hw : D ∈ residual H m) (j : ℕ) (hj : j ≤ m) : D (X ^ j) = 0 := by
  obtain ⟨dx, _, prod, _⟩ := hw
  induction j with
  | zero =>
    have h := prod 1 1 monic_one monic_one (Or.inl ⟨monic_one.mul monic_one, by simp⟩)
    simpa using h
  | succ j ih =>
    rw [pow_succ, prod _ _ (monic_X_pow _) monic_X (Or.inl
      ⟨(monic_X_pow _).mul monic_X, by rw [← pow_succ, natDegree_X_pow]; omega⟩),
      dx, ih (by omega), mul_zero, mul_zero, add_zero]

/-- The only field-specific input to the restriction and dimension arguments. -/
def Rigid (H : R) (m : ℕ) : Prop :=
  ∀ {D : R → K}, D ∈ residual H m →
    D H = 0 ∧ ∀ A : R, A.Monic → A.natDegree ≤ m → D A = 0

private theorem supported (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (hr : Rigid H m) (hw : D ∈ residual H m)
    (F : R) (hn : ¬ Good H m F) : D F = 0 := by
  obtain ⟨dh, low⟩ := hr hw
  by_cases hf : Recorded H m F
  · rcases hf with ⟨mf, df⟩ | rfl | ⟨P, mp, dp, rfl⟩
    · exact low _ mf df
    · exact dh
    have lt : P.natDegree < H.natDegree := by omega
    have mq := hH.sub_of_left (show P.degree < H.degree by
      rw [degree_eq_natDegree mp.ne_zero, degree_eq_natDegree hH.ne_zero]
      exact WithBot.coe_lt_coe.mpr lt)
    have dq : (H - P).natDegree = m + 1 :=
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt lt).trans dH
    have bad : ¬ Irreducible P ∨ ¬ Irreducible (H - P) := by
      by_contra! good
      exact hn ⟨mq, dq, good.2, by rwa [sub_sub_cancel], by rwa [sub_sub_cancel],
        by rw [sub_sub_cancel]; exact good.1⟩
    rw [hw.2.2.2 _ mp dp bad, dh, low P mp dp.le, sub_zero]
  · exact hw.2.1 _ hf

private theorem of_supported (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hw : ∀ Q, ¬ Good H m Q → D Q = 0) : D ∈ residual H m := by
  have short (A : R) (h : A.natDegree ≤ m) : D A = 0 := by
    apply hw
    intro good
    have := good.2.1
    omega
  refine ⟨short _ (by rw [natDegree_X]; omega), ?_, ?_, ?_⟩
  · intro Q h
    apply hw
    rintro ⟨_, _, _, hp, dp, _⟩
    exact h (Or.inr (Or.inr ⟨H - Q, hp, dp, (sub_sub_cancel _ _).symm⟩))
  · intro A B ma mb recAB
    have deg : (A * B).natDegree ≤ m + 1 := by
      rcases recAB with ⟨_, d⟩ | h | ⟨P, _, dp, h⟩
      · omega
      · rw [h, dH]
      · rw [h, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), dH]
    by_cases da : A.natDegree = 0
    · rw [short A (by omega), eq_one_of_monic_natDegree_zero ma da]; simp
    by_cases db : B.natDegree = 0
    · rw [short B (by omega), eq_one_of_monic_natDegree_zero mb db]; simp
    rw [ma.natDegree_mul mb] at deg
    rw [short A (by omega), short B (by omega), mul_zero, mul_zero, add_zero]
    exact hw _ (fun h => product_not_irred ma mb (by omega) (by omega) h.2.2.1)
  · intro P _ dp bad
    have dh : D H = 0 := hw _ (by
      intro good
      have h := good.2.2.2.2.1
      rw [sub_self, natDegree_zero] at h
      omega)
    rw [dh, short P dp.le, sub_zero]
    apply hw
    intro good
    have ip := good.2.2.2.2.2
    rw [sub_sub_cancel] at ip
    exact bad.elim (fun h => h ip) (fun h => h good.2.2.1)

/-- Evaluation on each actual high endpoint. A free assignment extends by zero. -/
def restrictEquivOfRigid (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (hr : Rigid H m) :
    residual H m ≃ₗ[K] ({Q // Good H m Q} → K) := by
  classical
  exact
    { toFun := fun D Q => D.val Q.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      invFun := fun f => ⟨fun Q => if h : Good H m Q then f ⟨Q, h⟩ else 0,
        of_supported dH hm (by intro Q h; simp [h])⟩
      left_inv := by
        intro D
        apply Subtype.ext
        funext Q
        by_cases h : Good H m Q
        · simp [h]
        · simp [h, supported hH dH hm hr D.property Q h]
      right_inv := by
        intro f
        funext Q
        simp [Q.property] }

/-- Subtract the ordinary derivative with its coefficient read at X. -/
def removeOrdinary : (R → K) →ₗ[K] (R → K) where
  toFun D F := D F - ι (derivative F) * D X
  map_add' := by intros; funext F; simp; ring
  map_smul' := by intros; funext F; simp; ring

def readings (H : R) (m : ℕ) : Submodule K (R → K) :=
  (residual H m).comap removeOrdinary

/-- Before normalization these are precisely Leibniz and the failed-row sum equations.
Outside the recording window use the ordinary derivative as the canonical extension. -/
theorem mem_readings_iff (H : R) (m : ℕ) (D : R → K) :
    D ∈ readings H m ↔
    (∀ F, ¬ Recorded H m F → D F = ι (derivative F) * D X) ∧
    (∀ A B : R, A.Monic → B.Monic → Recorded H m (A * B) →
      D (A * B) = ι A * D B + ι B * D A) ∧
    (∀ P : R, P.Monic → P.natDegree = m →
      (¬ Irreducible P ∨ ¬ Irreducible (H - P)) → D (H - P) = D H - D P) := by
  have mul (A B : R) :
      removeOrdinary D (A * B) = ι A * removeOrdinary D B + ι B * removeOrdinary D A ↔
      D (A * B) = ι A * D B + ι B * D A := by
    simp only [removeOrdinary, LinearMap.coe_mk, AddHom.coe_mk, derivative_mul, map_add, map_mul]
    constructor <;> intro h <;> linear_combination h
  have sum (P : R) :
      removeOrdinary D (H - P) = removeOrdinary D H - removeOrdinary D P ↔
      D (H - P) = D H - D P := by
    simp only [removeOrdinary, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨_, ho, hm, hs⟩
    exact ⟨fun F h => sub_eq_zero.mp (ho F h),
      fun A B a b d => (mul A B).mp (hm A B a b d),
      fun P p d h => (sum P).mp (hs P p d h)⟩
  · rintro ⟨ho, hm, hs⟩
    exact ⟨by simp [removeOrdinary], fun F h => sub_eq_zero.mpr (ho F h),
      fun A B a b d => (mul A B).mpr (hm A B a b d),
      fun P p d h => (sum P).mpr (hs P p d h)⟩

/-- The first coordinate is the multiple of the ordinary derivative. -/
def splitOrdinary (H : R) (m : ℕ) : readings H m ≃ₗ[K] K × residual H m where
  toFun D := (D.val X, ⟨removeOrdinary D.val, D.property⟩)
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  invFun u := ⟨fun F => u.2.val F + ι (derivative F) * u.1, by
    change removeOrdinary _ ∈ residual H m
    have hx : u.2.val X = 0 := u.2.property.1
    convert u.2.property using 1
    funext F
    simp [removeOrdinary, hx]⟩
  left_inv := by
    intro D
    apply Subtype.ext
    funext F
    simp [removeOrdinary]
  right_inv := by
    intro u
    have hx : u.2.val X = 0 := u.2.property.1
    apply Prod.ext
    · simp [hx]
    · apply Subtype.ext
      funext F
      simp [removeOrdinary, hx]

variable [Finite k]

/-- Count the ordinary direction and the independent successful high endpoints. -/
theorem finrank_of_rigid (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (hr : Rigid H m) :
    Module.finrank K (readings H m) = 1 + Nat.card {Q // Good H m Q} := by
  let _ := Fintype.ofFinite {Q // Good H m Q}
  let e := (splitOrdinary H m).trans
    ((LinearEquiv.refl K K).prodCongr (restrictEquivOfRigid hH dH hm hr))
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Nat.card_eq_fintype_card]

theorem hasGoldbach_of_rigid_iff (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (hr : Rigid H m) :
    HasGoldbachAtDegree H m ↔ 1 < Module.finrank K (readings H m) := by
  rw [finrank_of_rigid hH dH hm hr, lt_add_iff_pos_right, Nat.card_pos_iff]
  constructor
  · rintro ⟨_, P, mp, dp, ip, mq, dq, iq⟩
    exact ⟨⟨⟨H - P, mq, dq.trans dH, iq, by rwa [sub_sub_cancel],
      by rwa [sub_sub_cancel], by rwa [sub_sub_cancel]⟩⟩, inferInstance⟩
  · rintro ⟨⟨⟨Q, mq, dq, iq, mp, dp, ip⟩⟩, _⟩
    refine ⟨by omega, H - Q, mp, dp, ip, ?_⟩
    rw [sub_sub_cancel]
    exact ⟨mq, dq.trans dH.symm, iq⟩

end General

section Binary

local notation "k" => ZMod 2
local notation "R" => (ZMod 2)[X]
local notation "K" => RatFunc (ZMod 2)
local notation "ι" => algebraMap R K

variable {H : R} {m : ℕ} {D : R → K}

/-- At the common factor X+1 the product and the fixed sum have the same two terms. -/
private theorem linear_zero (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) (hw : D ∈ residual H m)
    (a : k) : D (X + C a) = 0 := by
  obtain ⟨dx, _, prod, rel⟩ := hw
  rcases (show ∀ t : k, t = 0 ∨ t = 1 by decide) a with rfl | rfl
  · simpa using dx
  have root : X + C (1 : k) ∣ H := by
    rw [C_1]
    exact dvd_trans (dvd_mul_left _ _) ((admissible_iff_dvd H).mp ha)
  obtain ⟨U, hu⟩ := root
  have mu : U.Monic := (monic_X_add_C _).of_mul_monic_left (hu ▸ hH)
  have du : U.natDegree = m := by
    rw [hu, (monic_X_add_C _).natDegree_mul mu, natDegree_X_add_C] at dH
    omega
  have eq : H - U = X * U := by rw [hu, C_1]; ring
  have hr := rel U mu du (Or.inr (by
    rw [eq]; exact product_not_irred monic_X mu (by simp) (by omega)))
  have hu' := prod (X + C 1) U (monic_X_add_C _) mu (Or.inr (Or.inl hu.symm))
  rw [← hu, C_1, map_add, map_one] at hu'
  rw [eq, prod _ _ monic_X mu (Or.inr (Or.inr ⟨U, mu, du, eq.symm⟩)), dx,
      mul_zero, add_zero, hu'] at hr
  rw [C_1]
  apply (mul_eq_zero.mp (show ι U * D (X + 1) = 0 by linear_combination -hr)).resolve_left
  exact embed_ne mu

/-- Rigidity of all low values at the given target, without a degree bound on D. -/
theorem low_zero (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) (hw : D ∈ residual H m) :
    D H = 0 ∧ ∀ A : R, A.Monic → A.natDegree ≤ m → D A = 0 := by
  let I := {A : R // A.Monic ∧ A.natDegree = m}
  let f : I → K := fun A => D A.val
  let V := Submodule.span k (Set.range f)
  have row (A : I) : ∃ a : k, ∃ P : I, ι (X + C a) * f A = D H - f P := by
    obtain ⟨a, p, d⟩ := align hH dH A.property.1 A.property.2
    have eq := hw.2.2.2 _ p d (Or.inr (by
      rw [sub_sub_cancel]
      exact product_not_irred (monic_X_add_C _) A.property.1 (by simp)
        (by rw [A.property.2]; omega)))
    rw [sub_sub_cancel, hw.2.2.1 _ _ (monic_X_add_C _) A.property.1
      (Or.inr (Or.inr ⟨_, p, d, (sub_sub_cancel _ _).symm⟩)),
      linear_zero hH dH hm ha hw, mul_zero, add_zero] at eq
    exact ⟨a, ⟨_, p, d⟩, eq⟩
  have mem (A : I) : f A ∈ V := Submodule.subset_span ⟨A, rfl⟩
  obtain ⟨a, P, e⟩ := row ⟨X ^ m, monic_X_pow _, natDegree_X_pow _⟩
  change ι (X + C a) * D (X ^ m) = _ at e
  rw [powers hw _ le_rfl, mul_zero] at e
  have dh := sub_eq_zero.mp e.symm
  have on_top : ∀ A : I, f A = 0 := by
    apply stable_zero f
    intro A
    obtain ⟨b, B, hb⟩ := row A
    have h : ι (X + C b) * f A ∈ V := by
      rw [hb, dh]; exact V.sub_mem (mem P) (mem B)
    rcases (show ∀ t : k, t = 0 ∨ t = 1 by decide) b with rfl | rfl
    · simpa using h
    · rw [C_1, map_add, map_one, add_mul, one_mul] at h
      exact (V.add_mem_iff_left (mem A)).mp h
  refine ⟨dh.trans (on_top P), ?_⟩
  intro A ma da
  let j := m - A.natDegree
  have mx : (X ^ j * A).Monic := (monic_X_pow j).mul ma
  have deg : (X ^ j * A).natDegree = m := by
    rw [(monic_X_pow j).natDegree_mul ma, natDegree_X_pow]; unfold j; omega
  have eq : D (X ^ j * A) = 0 := on_top ⟨_, mx, deg⟩
  rw [hw.2.2.1 _ _ (monic_X_pow _) ma (Or.inl ⟨mx, deg.le⟩),
    powers hw _ (by unfold j; omega), mul_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (embed_ne (monic_X_pow _))

theorem binary_rigid (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) : Rigid H m :=
  fun {_} hw => low_zero hH dH hm ha hw

def restrictEquiv (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) :
    residual H m ≃ₗ[K] ({Q // Good H m Q} → K) :=
  restrictEquivOfRigid hH dH hm (binary_rigid hH dH hm ha)

/-- Each full rational coordinate corresponds to exactly one binary leading coordinate. -/
theorem finrank_eq_leading (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) :
    Module.finrank K (residual H m) = Module.finrank k (F2Leading.residual H m) := by
  let _ := Fintype.ofFinite {Q // Good H m Q}
  rw [(restrictEquiv hH dH hm ha).finrank_eq, Module.finrank_pi,
    F2Leading.finrank_residual hH dH hm ha, Nat.card_eq_fintype_card]

theorem finrank_readings (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) :
    Module.finrank K (readings H m) = 1 + Nat.card {Q // Good H m Q} :=
  finrank_of_rigid hH dH hm (binary_rigid hH dH hm ha)

theorem hasGoldbach_iff_extra (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hm : 1 ≤ m) (ha : GoldbachLocallyAdmissible H) :
    HasGoldbachAtDegree H m ↔ 1 < Module.finrank K (readings H m) :=
  hasGoldbach_of_rigid_iff hH dH hm (binary_rigid hH dH hm ha)

end Binary

end

end FormalDerivativeParity.F2Rational
