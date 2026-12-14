import FormalDerivativeCollatz.MixedPairReadout
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A basis of rows retains all information of a table observation. -/

namespace FormalDerivativeCollatz

open Finset Matrix
set_option autoImplicit false
set_option maxHeartbeats 800000

def readoutMatrix (b : ℕ → ℕ) (n r : ℕ) : Matrix (Fin r) (Fin n) ℚ :=
  Matrix.of fun j i => (b (j.val+i.val) : ℚ)

private theorem rows_determine {n r : ℕ} (M : Matrix (Fin r) (Fin n) ℚ)
    {κ : Type} (a : κ → Fin r)
    (hs : Submodule.span ℚ (Set.range (M.row ∘ a)) = Submodule.span ℚ (Set.range M.row))
    (v w : Fin n → ℚ) (h : ∀ i, M.row (a i) ⬝ᵥ v = M.row (a i) ⬝ᵥ w) (j : Fin r) :
    M.row j ⬝ᵥ v = M.row j ⬝ᵥ w := by
  have ht : M.row j ∈ Submodule.span ℚ (Set.range (M.row ∘ a)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self j)
  generalize M.row j = z at ht ⊢
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct,add_dotProduct,hx,hy]
  | smul s x _ hx => rw [smul_dotProduct,smul_dotProduct,hx]

theorem readout_rank_capacity {n r q : ℕ} {α : Type} [Fintype α]
    (M : Matrix (Fin r) (Fin n) ℚ) (v : α → Fin n → ℚ)
    (f : α → Fin r → Fin q) (hf : Function.Injective f)
    (he : ∀ c j, M.row j ⬝ᵥ v c = ((f c j).val : ℚ)) :
    Fintype.card α ≤ q ^ M.rank := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℚ M.row
  let : Fintype κ := Fintype.ofInjective a ha
  have hr : M.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row,← hs,finrank_span_eq_card hi]
  have hinj : Function.Injective (fun c : α => fun i : κ => f c (a i)) := by
    intro c d hd
    apply hf
    funext j
    have hh := rows_determine M a hs (v c) (v d)
      (fun i => by rw [he,he,show f c (a i) = f d (a i) from congrFun hd i]) j
    rw [he,he] at hh
    apply Fin.ext
    exact_mod_cast hh
  rw [hr]
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

end FormalDerivativeCollatz
