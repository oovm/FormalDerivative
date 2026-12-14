import FormalDerivativeParity.Problems.FixedSumTransport

/-!
# 固定和方程在有限域上的 Frobenius 平移

当低端次数 m 不小于特征 p 时，从 m-p 次扰动出发。
差的最高允许次数每升一阶，导子差前允许的乘子次数就降低一阶。
-/

namespace FormalDerivativeParity.FrobeniusRational

open Polynomial F2Leading FixedSumTransport
open F2Rational (Rigid powers)

noncomputable section

variable {k : Type*} [Field k]
variable {H : k[X]} {D : k[X] → RatFunc k} {m d : ℕ}
local notation "K" => RatFunc k
local notation "ι" => algebraMap k[X] K

/-- A common reference U, and arbitrary coefficient of the difference at d.
Only differences of values occur, never D applied to a difference. -/
def Moving (m d : ℕ) (D : k[X] → K) (V : Submodule k K) : Prop :=
  ∃ U : k[X], U.Monic ∧ U.natDegree = m ∧
    ∀ t : k, ∃ P : k[X], P.Monic ∧ P.natDegree = m ∧
      (P - U).natDegree ≤ d ∧ (P - U).coeff d = t ∧
      ∀ L : k[X], L.natDegree + d ≤ m → ι L * (D U - D P) ∈ V

/-- Before reaching the next-to-leading coefficient both rows use the same factor. -/
theorem advance (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hw : D ∈ F2Rational.residual H m) (hd : d + 1 < m)
    {V : Submodule k K}
    (short : ∀ B : k[X], B.natDegree < m → ∀ a : k, ι B * D (X + C a) ∈ V)
    (move : Moving m d D V) : Moving m (d + 1) D V := by
  obtain ⟨U, mu, du, pick⟩ := move
  let c := H.coeff m - (X * U).coeff m - 1
  let S : k[X] → k[X] := fun A => H - (X + C c) * A
  have u : (S U).Monic ∧ (S U).natDegree = m := alignAt hH dH mu du
  refine ⟨S U, u.1, u.2, ?_⟩
  intro t
  obtain ⟨P, mp, dp, small, ct, diff⟩ := pick (-t)
  have deg : ((X : k[X]) * (P - U)).natDegree < m := by
    have e := natDegree_mul_le (p := (X : k[X])) (q := P - U)
    rw [natDegree_X] at e
    omega
  have cp := coeff_eq_zero_of_natDegree_lt deg
  rw [mul_sub, coeff_sub, sub_eq_zero] at cp
  have v : (S P).Monic ∧ (S P).natDegree = m := by
    have e := alignAt hH dH mp dp
    dsimp only at e
    rw [cp] at e
    exact e
  have sub : S P - S U = -((X + C c) * (P - U)) := by unfold S; ring
  refine ⟨S P, v.1, v.2, ?_, ?_, ?_⟩
  · rw [sub, natDegree_neg]
    apply natDegree_mul_le.trans
    rw [natDegree_X_add_C]
    omega
  · rw [sub, coeff_neg, add_mul, coeff_add, coeff_X_mul, ct, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : (P - U).natDegree < d + 1)]
    simp
  intro L dl
  have ex := diff (L * (X + C c)) (by
    have e := natDegree_mul_le (p := L) (q := X + C c)
    rw [natDegree_X_add_C] at e
    omega)
  have prod_lt : (L * (P - U)).natDegree < m := by
    have mul := natDegree_mul_le (p := L) (q := P - U)
    omega
  have ey := short (L * (P - U)) prod_lt c
  have ru := row hw mu du (by omega) u.1 u.2
  have rp := row hw mp dp (by omega) v.1 v.2
  change _ = D H - D (S U) at ru
  change _ = D H - D (S P) at rp
  rw [map_mul, map_sub] at ey
  rw [map_mul] at ex
  convert V.sub_mem ey ex using 1
  linear_combination ι L * (ru - rp)

/-- At d=m-1 the free coefficient chooses the desired next factor. -/
theorem finish (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    {V : Submodule k K} (move : Moving m (m - 1) D V) : Covers H m D V := by
  obtain ⟨U, _, _, pick⟩ := move
  refine ⟨U, ?_⟩
  intro c
  obtain ⟨P, mp, dp, _, ct, diff⟩ :=
    pick (H.coeff m - U.coeff (m - 1) - 1 - c)
  rw [coeff_sub] at ct
  have a := alignAt hH dH mp dp
  dsimp only at a
  have eq : H.coeff m - (X * P).coeff m - 1 = c := by
    have e : (X * P).coeff m = P.coeff (m - 1) := by
      simpa only [Nat.sub_add_cancel hm] using coeff_X_mul P (m - 1)
    rw [e]
    linear_combination -ct
  rw [eq] at a
  exact ⟨P, mp, dp, a.1, a.2, diff X (by rw [natDegree_X]; omega)⟩

/-- Propagate the available coefficient to degree m-1, without moving H or m. -/
theorem reach (hH : H.Monic) (dH : H.natDegree = m + 1)
    (hw : D ∈ F2Rational.residual H m) (hd : d < m)
    {V : Submodule k K}
    (short : ∀ B : k[X], B.natDegree < m → ∀ a : k, ι B * D (X + C a) ∈ V)
    (move : Moving m d D V) : Covers H m D V := by
  have all (i : ℕ) (hi : d ≤ i) (lt : i < m) : Moving m i D V := by
    induction i, hi using Nat.le_induction with
    | base => exact move
    | succ i _ ih => exact advance hH dH hw lt short (ih (by omega))
  exact finish hH dH (by omega) (all (m - 1) (by omega) (by omega))

/-- Multiplication suffices for the power rule, within the recorded degree bound. -/
private theorem linear_power (hw : D ∈ F2Rational.residual H m) (u : k)
    (i : ℕ) (hi : i + 1 ≤ m) :
    D ((X + C u) ^ (i + 1)) = ((i + 1 : ℕ) : K) * ι (X + C u) ^ i * D (X + C u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ml := monic_X_add_C u
    rw [pow_succ (X + C u) (i + 1), hw.2.2.1 _ _ (ml.pow _) ml (Or.inl
      ⟨(ml.pow _).mul ml, by rw [← pow_succ, natDegree_pow, natDegree_X_add_C, mul_one]; exact hi⟩),
      ih (by omega), map_pow]
    simp only [Nat.cast_succ]
    ring

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The characteristic annihilates the coefficient of the linear p-th power. -/
private theorem frobenius_zero (hw : D ∈ F2Rational.residual H m) (hp : p ≤ m)
    (u : k) : D ((X + C u) ^ p) = 0 := by
  have pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have e := linear_power hw u (p - 1) (by omega)
  rw [Nat.sub_add_cancel pos, CharP.cast_eq_zero K p, zero_mul, zero_mul] at e
  exact e

variable [Finite k]

/-- Every t is realized with both readings zero; no relation for a general sum is used. -/
theorem start (hw : D ∈ F2Rational.residual H m) (hp : p ≤ m) (V : Submodule k K) :
    Moving m (m - p) D V := by
  refine ⟨X ^ m, monic_X_pow _, natDegree_X_pow _, ?_⟩
  intro t
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective (frobenius_inj k p) t
  rw [frobenius_def] at hu
  let P : k[X] := X ^ (m - p) * (X + C u) ^ p
  have ml := monic_X_add_C u
  have mp : P.Monic := (monic_X_pow _).mul (ml.pow _)
  have dp : P.natDegree = m := by
    unfold P
    rw [(monic_X_pow _).natDegree_mul (ml.pow _), natDegree_X_pow,
      natDegree_pow, natDegree_X_add_C, mul_one, Nat.sub_add_cancel hp]
  have delta : P - X ^ m = C t * X ^ (m - p) := by
    unfold P
    rw [add_pow_char, ← map_pow, hu, mul_add, ← pow_add, Nat.sub_add_cancel hp]
    ring
  have z : D P = 0 := by
    unfold P
    rw [hw.2.2.1 _ _ (monic_X_pow _) (ml.pow _) (Or.inl ⟨mp, dp.le⟩),
      powers hw _ (by omega), frobenius_zero p hw hp, mul_zero, mul_zero, add_zero]
  refine ⟨P, mp, dp, ?_, ?_, ?_⟩
  · rw [delta]
    apply natDegree_mul_le.trans
    simp
  · rw [delta, coeff_C_mul]; simp [coeff_X_pow]
  · intro L _
    rw [powers hw _ le_rfl, z, sub_self, mul_zero]
    exact V.zero_mem

/-- Full low-degree rigidity over any fixed finite field with m at least its characteristic. -/
theorem rigid (hH : H.Monic) (dH : H.natDegree = m + 1) (hp : p ≤ m) : Rigid H m := by
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  apply rigid_of_cover hH dH (by omega)
  intro D hw V short
  exact reach hH dH hw (by omega : m - p < m) short (start p hw hp V)

theorem finrank_readings (hH : H.Monic) (dH : H.natDegree = m + 1) (hp : p ≤ m) :
    Module.finrank K (F2Rational.readings H m) = 1 + Nat.card {Q // Good H m Q} :=
  F2Rational.finrank_of_rigid hH dH ((Fact.out : Nat.Prime p).pos.trans_le hp) (rigid p hH dH hp)

theorem hasGoldbach_iff_extra (hH : H.Monic) (dH : H.natDegree = m + 1) (hp : p ≤ m) :
    HasGoldbachAtDegree H m ↔ 1 < Module.finrank K (F2Rational.readings H m) :=
  F2Rational.hasGoldbach_of_rigid_iff hH dH ((Fact.out : Nat.Prime p).pos.trans_le hp)
    (rigid p hH dH hp)

end

end FormalDerivativeParity.FrobeniusRational
