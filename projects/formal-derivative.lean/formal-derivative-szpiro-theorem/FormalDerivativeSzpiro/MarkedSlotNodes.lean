import FormalDerivativeSzpiro.MarkedSlotRound

/-! Bad reductions of a finite list are bounded by the norms of
its nonzero pairwise differences, independently of the power. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Finset

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {z : Fin n → 𝓞 K}

theorem slot_node_cutoff (hz : Function.Injective z) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      Function.Injective (f ∘ z) := by
  let cost (v : Fin n × Fin n) := Ideal.absNorm (Ideal.span {z v.1 - z v.2})
  refine ⟨univ.sup cost,?_⟩
  intro p hp f hbig i j he
  by_contra hij
  have hv : z i - z j ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact he
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    (((RingHom.ker f).span_singleton_le_iff_mem).mpr hv)
  rw [zmod_kernel_norm] at hd
  have hlo : p ≤ cost (i,j) := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h =>
    sub_ne_zero.mpr (hz.ne hij) (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))) hd
  exact hbig.not_ge (hlo.trans (le_sup (f := cost) (mem_univ _)))

end FormalDerivative.Szpiro.FieldProfile.Line
