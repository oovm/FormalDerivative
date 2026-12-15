import FormalDerivativeCollatz.CoupledPeakOffset

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Read out the whole residue table at one fixed intermediate target. -/
theorem WordScale.offset_table {X A q m : ℕ} (h : WordScale X A q)
    (hm : wordCost m ≤ q) :
    let D := A+7*q+4*(gridOrder X).sqrt
    ∃ Y : Finset ℕ, Y.card = 2^(q-wordCost m) ∧ ∀ y ∈ Y,
      ∃ U : (Fin m → Fin 2) → ℕ,
        (∀ f, WordPoint A (4*(gridOrder X).sqrt) q m f (U f) ∧
          ordinary^[A+8*wordCost m] (U f+1) = y ∧
          fineOffset D (U f+1) ≤ 2^(A+7*q)) ∧
        Bijective (fun f => (⟨(fineOffset D (U f+1)/2^A)%2^m,
          Nat.mod_lt _ (by positivity)⟩ : Fin (2^m))) := by
  intro D
  obtain ⟨Y,hY,hy⟩ := h.targets hm
  refine ⟨Y,hY,?_⟩
  intro y hr
  choose U hu he using hy y hr
  refine ⟨U,?_,?_⟩
  · intro f
    refine ⟨hu f,he f,?_⟩
    obtain ⟨_,e,_,_,_,ha,_,hb⟩ := (hu f).offset
    unfold D
    rw [ha,pow_add 2 A]
    exact Nat.mul_le_mul_left _ hb
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    intro f g hf
    exact ((hu f).offset_iff (hu g)).mp (congrArg Fin.val hf)

end FormalDerivativeCollatz.Coupling
