module

public import FormalDerivativeElementary.TrimmedMeshCover
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

public section

/-! Arbitrary integral lifts of a half-open mesh give one representative per log period. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

@[expose] def liftedLogDomain (N : ℕ) (L : ℝ) (c : ℕ → ℝ) (f : ℕ → ℤ) : Set ℝ :=
  {x | ∃ i < N, x ∈ Set.Ico (c i + f i * L) (c (i+1) + f i * L)}

variable {α : Type*} {P : Finset α} {y : α → ℝ} {N : ℕ} {L ε : ℝ} {c : ℕ → ℝ}

theorem dispersedMesh.cut_le (h : dispersedMesh P y N L ε c) (hL : 0 < L)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hN : 0 < N := by omega
    exact (ih (by omega)).trans (sub_nonneg.mp
      ((by positivity : 0 ≤ L/N/2).trans (h.2.2.1 j (by omega)).1))

theorem dispersedMesh.cell_floor (h : dispersedMesh P y N L ε c) (hL : 0 < L)
    {i : ℕ} (hi : i < N) {x : ℝ} {k : ℤ}
    (hx : x ∈ Set.Ico (c i + k * L) (c (i+1) + k * L)) :
    ⌊x/L⌋ = k := by
  have hl := h.cut_le hL (Nat.zero_le i) hi.le
  have hr := h.cut_le hL (show i+1 ≤ N from hi) le_rfl
  rw [h.1] at hl
  rw [h.2.1] at hr
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hL).mpr (by linarith only [hl,hx.1]),
    (div_lt_iff₀ hL).mpr (by linarith only [hr,hx.2])⟩

theorem dispersedMesh.cell_unique (h : dispersedMesh P y N L ε c) (hL : 0 < L)
    {i j : ℕ} (hi : i < N) (hj : j < N) {x : ℝ} {k l : ℤ}
    (hx : x ∈ Set.Ico (c i + k * L) (c (i+1) + k * L))
    (hy : x ∈ Set.Ico (c j + l * L) (c (j+1) + l * L)) : i = j ∧ k = l := by
  have he := (h.cell_floor hL hi hx).symm.trans (h.cell_floor hL hj hy)
  subst l
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i j with hl | he | hr
  · exact ((not_lt_of_ge ((add_le_add_left (h.cut_le hL hl hj.le) _).trans hy.1)) hx.2).elim
  · exact he
  · exact ((not_lt_of_ge ((add_le_add_left (h.cut_le hL hr hi.le) _).trans hx.1)) hy.2).elim

theorem dispersedMesh.fundamental (h : dispersedMesh P y N L ε c) (hL : 0 < L)
    (f : ℕ → ℤ) (x : ℝ) : ∃! k : ℤ, x + k * L ∈ liftedLogDomain N L c f := by
  let a := ⌊x/L⌋
  have hl : (a:ℝ)*L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hr : x < ((a:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  obtain ⟨i,hi,hl',hr'⟩ := half_open_cell (c := c) (N := N) (z := x - a*L)
    (by rw [h.1]; linarith only [hl]) (by rw [h.2.1]; linarith only [hr])
  refine ⟨f i - a, ⟨i,hi,?_⟩,?_⟩
  · rw [Int.cast_sub]
    constructor <;> linarith only [hl',hr']
  · rintro k ⟨j,hj,hj₁,hj₂⟩
    have h₁ : x ∈ Set.Ico (c i + a*L) (c (i+1) + a*L) := by
      constructor <;> linarith only [hl',hr']
    have h₂ : x ∈ Set.Ico (c j + ((f j-k:ℤ):ℝ)*L) (c (j+1) + ((f j-k:ℤ):ℝ)*L) := by
      rw [Int.cast_sub]
      constructor <;> linarith only [hj₁,hj₂]
    obtain ⟨rfl,ha⟩ := h.cell_unique hL hi hj h₁ h₂
    omega

end FormalDerivativeElementary
