import FormalDerivativeSzpiro.MarkedTraceSeparation

/-! Remove the dyadic allowance before counting repeated orders. The surviving support of a later level avoids every fixed finite list. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

open Filter
variable {K : Type*} [Field K] [NumberField K]

noncomputable def freshOrder (P : Place K) (z : K) : ℤ :=
  max 0 (ord P z - 1 - ord P 2)

theorem trace_two_nonneg (P : Place K) : 0 ≤ ord P 2 := by
  let v := P.valuation K
  have h : v 2 ≤ 1 := by
    rw [show (2:K) = 1+1 by norm_num]
    exact v.map_add_le (map_one _).le (map_one _).le
  rw [show v 2 = _ from ord_spec P (by norm_num : (2:K) ≠ 0),
    ← WithZero.exp_zero,WithZero.exp_le_exp] at h
  omega

theorem fresh_order_unique (P : Place K) (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    (hp : ∀ i, u i + 1 ≠ 0) {i j : ℕ} (hij : i < j)
    (hi : freshOrder P (u i + 1) ≠ 0) : freshOrder P (u j + 1) = 0 := by
  unfold freshOrder at *
  have h := trace_orbit_order P u hu hij (hp i) (hp j) (by omega)
  omega

theorem fresh_order_avoids (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    (hp : ∀ i, u i + 1 ≠ 0) (S : Finset (Place K)) :
    ∀ᶠ n : ℕ in atTop, ∀ P ∈ S, freshOrder P (u n + 1) = 0 := by
  refine (eventually_all_finset S).mpr fun P _ => ?_
  by_cases h : ∃ i, freshOrder P (u i + 1) ≠ 0
  · obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj using fresh_order_unique P u hu hp hj hi
  · push Not at h
    exact Eventually.of_forall h

theorem fresh_order_support {z : K} (hz : z ≠ 0) :
    Function.HasFiniteSupport (fun P : Place K => (freshOrder P z : ℝ)*weight P) := by
  refine (finite_nonunit hz).subset ?_
  intro P hP he
  have ho : ord P z = 0 := by
    rw [ord_spec P hz,← WithZero.exp_zero,WithZero.exp_inj] at he
    omega
  have hh := trace_two_nonneg P
  have hf : freshOrder P z = 0 := by unfold freshOrder; omega
  exact hP (by simp [hf])

noncomputable def freshMass (S : Finset (Place K)) (z : K) : ℝ :=
  ∑ᶠ P : Place K, if P ∈ S then 0 else (freshOrder P z : ℝ)*weight P

theorem fresh_mass_avoids (u : ℕ → K) (hu : ∀ i, u (i+1) = (u i)^2)
    (hp : ∀ i, u i + 1 ≠ 0) (S : Finset (Place K)) :
    ∀ᶠ n : ℕ in atTop, freshMass S (u n + 1) = freshMass ∅ (u n + 1) := by
  filter_upwards [fresh_order_avoids u hu hp S] with n hn
  refine finsum_congr fun P => ?_
  by_cases h : P ∈ S
  · simp [hn P h]
  · simp [h]

end FormalDerivative.Szpiro.FieldProfile.Line
