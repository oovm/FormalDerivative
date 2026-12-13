import FormalDerivativeRiemann.DedekindTableObstruction
import Mathlib.Data.Nat.ChineseRemainder

/-!
# 任意有限批素数上同时没有根的二次整系数多项式
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem missed_quadratic_value (p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ, ∀ x : ZMod p, x - x^2 ≠ d := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f (x : ZMod p) := x - x^2
  have hn : ¬ Function.Surjective f := by
    intro hs
    have hi := (Finite.injective_iff_surjective.mpr hs)
    exact zero_ne_one (hi (show f 0 = f 1 by simp [f]))
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨y,hy⟩ := hn
  exact ⟨y.val,fun x => by rw [ZMod.natCast_zmod_val]; exact hy x⟩

theorem exists_simultaneous_quadratic_miss (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ d : ℕ, 0 < d ∧ d < 2 * ∏ p ∈ S, p ∧
      ∀ p ∈ S, ∀ x : ZMod p, x - x^2 ≠ d := by
  classical
  have aux (p : ℕ) : ∃ d : ℕ, p ∈ S → ∀ x : ZMod p, x - x^2 ≠ d := by
    by_cases hp : p ∈ S
    · obtain ⟨d,hd⟩ := missed_quadratic_value p (hS p hp)
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose a ha using aux
  have hs : ∀ p ∈ S, id p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hpair : Set.Pairwise (↑S : Set ℕ) (fun p q => (id p).Coprime (id q)) :=
    fun p hp q hq hne => (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne
  let r := Nat.chineseRemainderOfFinset a id S hs hpair
  let M := ∏ p ∈ S, p
  have hM : 0 < M := prod_pos fun p hp => (hS p hp).pos
  have hr : r.val < M := Nat.chineseRemainderOfFinset_lt_prod a id hs hpair
  refine ⟨r.val + M, by omega, by omega, ?_⟩
  intro p hp x
  have hd : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr
    (dvd_prod_of_mem (fun i => i) hp)
  have he : (r.val : ZMod p) = (a p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (r.property p hp)
  rw [Nat.cast_add,hd,add_zero,he]
  exact ha p hp x

end FormalDerivativeRiemann.Dedekind
