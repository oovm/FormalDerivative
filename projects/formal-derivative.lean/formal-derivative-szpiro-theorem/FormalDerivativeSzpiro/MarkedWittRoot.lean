import FormalDerivativeSzpiro.MarkedWittDegree

/-! Only the first two coordinates are certified to be p-th powers.
Truncation before subtraction keeps the carry, without making any
assumption on higher slots. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {p : ℕ} [Fact p.Prime] {a : WittVector p (ZMod p)[X]}

noncomputable def wittRoot (a : WittVector p (ZMod p)[X]) : WittVector p (ZMod p)[X] :=
  WittVector.mk p (fun i => contract p (a.coeff i))

theorem witt_root_expand (h : wittSlope a = 0) (i : ℕ) (hi : i < 2) :
    expand (ZMod p) p ((wittRoot a).coeff i) = a.coeff i := by
  have hd : derivative (a.coeff i) = 0 := by
    obtain ⟨h0,h1⟩ := (witt_slope_zero_iff a).mp h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  exact expand_contract p hd (Fact.out : Nat.Prime p).ne_zero

theorem witt_root_degree (h : wittSlope a = 0) (i : ℕ) (hi : i < 2) :
    ((wittRoot a).coeff i).natDegree * p = (a.coeff i).natDegree := by
  rw [← natDegree_expand, witt_root_expand h i hi]

theorem witt_root_translate (h : wittSlope a = 0) (c : WittVector p (ZMod p))
    (i : ℕ) (hi : i < 2) :
    expand (ZMod p) p ((wittRoot a - WittVector.map C c).coeff i) =
      (a - WittVector.map C c).coeff i := by
  let F := (expand (ZMod p) p).toRingHom
  have hc : WittVector.map F (WittVector.map C c) = WittVector.map C c := by
    apply WittVector.ext
    intro j
    rw [WittVector.map_coeff, WittVector.map_coeff]
    exact expand_C _ _
  have he : WittVector.truncate 2 (WittVector.map F (wittRoot a)) = WittVector.truncate 2 a := by
    apply TruncatedWittVector.ext
    intro j
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact witt_root_expand h j.val j.isLt
  have hs : WittVector.truncate 2 (WittVector.map F (wittRoot a - WittVector.map C c)) =
      WittVector.truncate 2 (a - WittVector.map C c) := by
    rw [map_sub, hc, map_sub, he, map_sub]
  have hv := congrArg (fun v : TruncatedWittVector p 2 (ZMod p)[X] => v.coeff ⟨i,hi⟩) hs
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at hv
  exact hv

end FormalDerivative.Szpiro.FieldProfile.Line
