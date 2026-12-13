module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

public section

/-! One bound on the norms of pairwise differences separates all the reductions, independently of the place above the rational prime. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Ideal

variable {L ι : Type*} [Field L] [NumberField L] [Fintype ι]

noncomputable def separationNorm (r : ι → 𝓞 L) : ℕ :=
  ∑ i, ∑ j, Ideal.absNorm (Ideal.span ({r i - r j} : Set (𝓞 L)))

theorem integral_reduction_injective (r : ι → 𝓞 L) (hr : Function.Injective r)
    {p : ℕ} (hp : separationNorm r < p) {E : Type*} [Field E] [CharP E p]
    (π : 𝓞 L →+* E) : Function.Injective (fun i => π (r i)) := by
  intro i j he
  by_contra hne
  let I := Ideal.span ({r i - r j} : Set (𝓞 L))
  have hn : I ≠ ⊥ := by
    exact fun h => (hr.ne hne) (sub_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
  have hker : I ≤ RingHom.ker π := by
    unfold I
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr he
  have h0 := RingHom.mem_ker.mp (hker (Ideal.absNorm_mem I))
  rw [map_natCast, CharP.cast_eq_zero_iff E p] at h0
  have hh : Ideal.absNorm I ≤ separationNorm r := by
    unfold separationNorm
    exact le_trans (single_le_sum (f := fun k => Ideal.absNorm
      (Ideal.span ({r i - r k} : Set (𝓞 L)))) (fun _ _ => Nat.zero_le _) (mem_univ j))
      (single_le_sum (f := fun a => ∑ b, Ideal.absNorm
        (Ideal.span ({r a - r b} : Set (𝓞 L)))) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)) h0).trans hh)

end FormalDerivativeElementary
