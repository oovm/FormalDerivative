import FormalDerivativeCollatz.ReadoutRank

/-! Count all nine-valued input tables using the rational rank of
the binary sliding-window matrix. -/

namespace FormalDerivativeCollatz

open Finset Matrix
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n r : ℕ} {b : ℕ → ℕ}

private def tableNat (c : Fin n → Fin 9) (i : ℕ) : ℕ :=
  if hi : i < n then (c ⟨i,hi⟩).val else 0

private theorem table_cap (c : Fin n → Fin 9) (i : ℕ) (hi : i < n) : tableNat c i ≤ 8 := by
  rw [tableNat,dite_eq_left hi]
  exact Nat.le_of_lt_succ (c _).isLt

theorem SeparatesTables.rank_bound (hs : SeparatesTables b n r) (hb : ∀ j, b j ≤ 1) :
    9^n ≤ (8*n+1)^(readoutMatrix b n r).rank := by
  let v := fun (c : Fin n → Fin 9) (i : Fin n) => ((c i).val : ℚ)
  have cap (c : Fin n → Fin 9) (j : Fin r) :
      shiftedTotal b (tableNat c) n j.val < 8*n+1 := by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _i ∈ range n, 8 := by
        apply sum_le_sum
        intro i hi
        exact Nat.mul_le_mul (table_cap c i (mem_range.mp hi)) (hb _) |>.trans (by decide)
      _ = 8*n := by simp [Nat.mul_comm]
  let f := fun c j => (⟨_, cap c j⟩ : Fin (8*n+1))
  have hf : Function.Injective f := by
    intro c d he
    have hi := hs (tableNat c) (tableNat d) (table_cap c) (table_cap d)
      (fun j hj => congrArg Fin.val (congrFun he ⟨j,hj⟩))
    funext i
    apply Fin.ext
    simpa only [tableNat,dite_eq_left i.isLt] using hi i.val i.isLt
  have hv (c : Fin n → Fin 9) (j : Fin r) :
      (readoutMatrix b n r).row j ⬝ᵥ v c = ((f c j).val : ℚ) := by
    change (∑ i : Fin n, (b (j.val+i.val) : ℚ)*((c i).val : ℚ)) =
      ((∑ i ∈ range n, tableNat c i*b (j.val+i) : ℕ) : ℚ)
    rw [← Fin.sum_univ_eq_sum_range]
    push_cast
    apply sum_congr rfl
    intro i _
    simp [tableNat,i.isLt,mul_comm]
  simpa only [Fintype.card_fun,Fintype.card_fin] using readout_rank_capacity _ v f hf hv

theorem MixedEntry.rank_bounds {y s : ℕ} (hy : MixedEntry y) (hs : 64*(y+8) ≤ 8^s) :
    ∃ u : ℕ → ℕ, DualPair u ∧ pairBit u 0 = 0 ∧ y+7 = 3*u 0 ∧
      ∀ n : ℕ, let r := 19*(n+2)+s
               9^n ≤ (8*n+1)^(readoutMatrix (pairBit u) n r).rank ∧
               9^n ≤ (8*n+1)^(readoutMatrix (pairBit (pairAdjacent u)) n r).rank := by
  obtain ⟨u,hu,hb,he,ht⟩ := hy.two_readouts hs
  refine ⟨u,hu,hb,he,fun n => ⟨(ht n).1.rank_bound (fun j => (hu.1.bit j).2),?_⟩⟩
  have ha := (ht n).2
  rw [show (fun j => pairBit u j + pairBit u (j+1)) = pairBit (pairAdjacent u) from
    funext (fun j => (hu.1.adjacent_bit j).symm)] at ha
  exact ha.rank_bound (fun j => (hu.2.bit j).2)

end FormalDerivativeCollatz
