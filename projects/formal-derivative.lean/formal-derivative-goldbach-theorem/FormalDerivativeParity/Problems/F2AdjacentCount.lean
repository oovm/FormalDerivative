import FormalDerivativeParity.Problems.F2LeadingReading

/-!
# 二元域低端计数和相容读数

将以短端为变量的计数逐项送回本组的读数空间。最后的定理将一致估计作为
显式前提，保留每个给定目标的量词和原域上的相邻次数。
-/

namespace FormalDerivativeParity.F2Leading

open Polynomial Filter
open scoped Classical
noncomputable section

local notation "K" => ZMod 2
local notation "R" => (ZMod 2)[X]

theorem admissible_iff_dvd (H : R) :
    GoldbachLocallyAdmissible H ↔ (X * (X + 1) : R) ∣ H := by
  rw [f2_locallyAdmissible_iff]
  constructor
  · intro h
    have hx : X ∣ H := by
      simpa using (dvd_iff_isRoot.mpr (show H.IsRoot 0 from h 0))
    obtain ⟨A, rfl⟩ := hx
    have ha : A.eval 1 = 0 := by simpa using h 1
    have hv : X + 1 ∣ A := by
      simpa [CharTwo.sub_eq_add] using
        (dvd_iff_isRoot.mpr (show A.IsRoot 1 from ha))
    exact mul_dvd_mul_left _ hv
  · rintro ⟨A, rfl⟩ x
    rcases (show ∀ v : K, v = 0 ∨ v = 1 by decide) x with rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]

/-- The only input needed from an enumeration is its precise membership theorem. -/
def IsMonicLayer (layer : ℕ → Finset R) : Prop :=
  ∀ {n : ℕ} {F : R}, F ∈ layer n ↔ F.Monic ∧ F.natDegree = n

def shortPairs (layer : ℕ → Finset R) (n : ℕ) (H : R) : Finset R :=
  (layer (n - 1)).filter fun P => Irreducible P ∧ P + H ∈ layer n ∧ Irreducible (P + H)

variable {layer : ℕ → Finset R} {H : R} {m : ℕ}

/-- Switch endpoints without forgetting either degree or counting a position twice. -/
def switchEndpoint (hl : IsMonicLayer layer) (H : R) (m : ℕ) :
    ↥(shortPairs layer (m + 1) H) ≃ {Q // Good H m Q} where
  toFun p := ⟨H - p.val, by
    have hp := Finset.mem_filter.mp p.property
    rw [Nat.add_sub_cancel] at hp
    obtain ⟨mp, dp⟩ := hl.mp hp.1
    obtain ⟨mq, dq⟩ := hl.mp hp.2.2.1
    have h : H - p.val = p.val + H := by rw [CharTwo.sub_eq_add, add_comm]
    exact ⟨by rw [h]; exact mq, by rw [h]; exact dq, by rw [h]; exact hp.2.2.2,
      by rw [sub_sub_cancel]; exact mp, by rw [sub_sub_cancel]; exact dp,
      by rw [sub_sub_cancel]; exact hp.2.1⟩⟩
  invFun q := ⟨H - q.val, by
    obtain ⟨mq, dq, iq, mp, dp, ip⟩ := q.property
    apply Finset.mem_filter.mpr
    rw [Nat.add_sub_cancel]
    have h : H - q.val + H = q.val := by
      rw [add_comm, ← CharTwo.sub_eq_add, sub_sub_cancel]
    rw [h]
    exact ⟨hl.mpr ⟨mp, dp⟩, ip, hl.mpr ⟨mq, dq⟩, iq⟩⟩
  left_inv := fun p => Subtype.ext (sub_sub_cancel H p.val)
  right_inv := fun q => Subtype.ext (sub_sub_cancel H q.val)

theorem finrank_eq_shortCount (hl : IsMonicLayer layer)
    (hH : H.Monic) (dH : H.natDegree = m + 1) (hm : 1 ≤ m)
    (hlocal : GoldbachLocallyAdmissible H) :
    Module.finrank K (residual H m) = (shortPairs layer (m + 1) H).card := by
  rw [finrank_residual hH dH hm hlocal, ← Nat.card_congr (switchEndpoint hl H m),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A uniform estimate for the short-end count implies the fixed-field goal.
Taking tolerance one is sufficient. The scale may depend on the entire target. -/
theorem fixedField_of_shortCount (hl : IsMonicLayer layer) (scale : ℕ → R → ℝ)
    (estimate : ∀ᶠ n : ℕ in atTop, ∀ H : R, H.Monic → H.natDegree = n →
      (X * (X + 1) : R) ∣ H →
      dist ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (shortPairs layer n H).card / scale n H) 1 < 1) :
    @FixedFieldGoldbach (ZMod 2) _ _ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp estimate
  refine ⟨max N 2, fun H hH hn hadm => ?_⟩
  have high := (le_max_right N 2).trans hn
  let m := H.natDegree - 1
  have hm : 1 ≤ m := by unfold m; omega
  have dH : H.natDegree = m + 1 := by unfold m; omega
  have bound := hN _ ((le_max_left N 2).trans hn) H hH rfl ((admissible_iff_dvd H).mp hadm)
  rw [dH, ← finrank_eq_shortCount hl hH dH hm hadm] at bound
  apply (exists_iff hH dH hm hadm).mpr
  by_contra! h
  have : Subsingleton (residual H m) := ⟨fun a b => (h a).trans (h b).symm⟩
  simp [Module.finrank_zero_of_subsingleton, Real.dist_eq] at bound

end

end FormalDerivativeParity.F2Leading
