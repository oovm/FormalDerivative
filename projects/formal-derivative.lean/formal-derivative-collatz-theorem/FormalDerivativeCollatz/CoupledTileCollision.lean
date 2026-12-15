import FormalDerivativeCollatz.CoupledCutLayers
import FormalDerivativeCollatz.CoupledBinaryWords

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A block can reuse the offset of any representative with its parity word.
    The translation u stays independent of the actual orbit time t. -/
theorem tile_reuse {x t l v : ℕ} (u : ℕ)
    (hw : ∀ i < l, shortcut^[i] (shortcut^[t] x) % 2 = shortcut^[i] v % 2) :
    (2:ℤ)^u * cutValue x (t+l) =
      3^oddSteps l v * (2^u * cutValue x t) +
        2^(u+t) * (fineOffset l v : ℤ) := by
  obtain ⟨ho,hf⟩ := fine_same_word hw
  have he := cutError_eq x t l
  unfold cutError at he
  rw [ho,hf] at he
  rw [pow_add]
  linear_combination (2:ℤ)^u * he

/-- A repeated future of length l adds l levels of divisibility to the common
    time b. The same pair works at every translated level. -/
theorem tile_collision {x a b l : ℕ} (hab : a ≤ b)
    (hne : shortcut^[a] x ≠ shortcut^[b] x)
    (hw : ∀ i < l, shortcut^[i] (shortcut^[a] x) % 2 =
      shortcut^[i] (shortcut^[b] x) % 2) (u : ℕ) :
    let z := (2:ℤ)^(b-a) * cutValue x a - cutValue x b
    2^u * z ≠ 0 ∧ (2:ℤ)^(u+b+l) ∣ 2^u * z := by
  have hd : (2:ℤ)^l ∣ (shortcut^[a] x : ℤ) - shortcut^[b] x := by
    simpa using Nat.modEq_iff_dvd.mp (parity_word_mod hw).symm
  have he : (2:ℤ)^(b-a) * cutValue x a - cutValue x b =
      2^b * ((shortcut^[a] x : ℤ) - shortcut^[b] x) := by
    unfold cutValue
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hab,mul_sub]
  dsimp only
  rw [he,← mul_assoc,← pow_add,pow_add (2:ℤ) (u+b) l]
  exact ⟨mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hne)),
    mul_dvd_mul_left _ hd⟩

/-- If a family of translated collisions is independent, its first s members
    force at least s early basis slots. -/
theorem tile_prefix_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : ℕ} (W : Submodule K V) (z : Fin s → V)
    (hi : LinearIndependent K z) (hz : ∀ i, z i ∈ W) :
    s ≤ Module.finrank K W := by
  have hle : Submodule.span K (Set.range z) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hz i)
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi,Fintype.card_fin] at h
  exact h

end FormalDerivativeCollatz.Coupling
