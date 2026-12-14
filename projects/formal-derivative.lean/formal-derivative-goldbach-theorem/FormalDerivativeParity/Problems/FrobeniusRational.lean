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

end

end FormalDerivativeParity.FrobeniusRational
