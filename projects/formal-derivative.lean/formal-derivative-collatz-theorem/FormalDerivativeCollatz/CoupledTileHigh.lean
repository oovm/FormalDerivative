import FormalDerivativeCollatz.CoupledTileFlow

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A low input cannot grow past the word modulus within the next q steps. -/
theorem tile_dip_tail {x h q v : ℕ} (hx : x < 2^h) (hv : v ≤ q) :
    shortcut^[v] x < 2^(q+h) := by
  have hb : shortcut^[v] x ≤ 2^v*x := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      have hs (y : ℕ) : shortcut y ≤ 2*y := by unfold shortcut; split <;> omega
      exact (hs _).trans (Nat.mul_le_mul_left _ (ih (by omega)))
  rw [pow_add]
  exact hb.trans_lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)).trans_lt
    (Nat.mul_lt_mul_of_pos_left hx (by positivity)))

/-- If every proposed window has a dip, its next q starting positions give
    q distinct low inputs and thus q distinct words, even across windows. -/
theorem tile_high_window {x b h q L m : ℕ} (hq : 0 < q)
    (hb : (m+1)*(L+q) ≤ b)
    (hin : ∀ i ≤ b, ∀ j ≤ b, shortcut^[i] x = shortcut^[j] x → i = j)
    (hc : ((range (b+1)).image (fun i => inputWord (q+h) (shortcut^[i] x))).card ≤ m*q) :
    ∃ i < m+1, ∀ t ≤ L, 2^h ≤ shortcut^[i*(L+q)+t] x := by
  classical
  by_contra! hn
  have low (i : Fin (m+1)) : ∃ t ≤ L, shortcut^[i.val*(L+q)+t] x < 2^h :=
    hn i.val i.isLt
  choose d hd hlo using low
  let pos (u : Fin (m+1) × Fin q) := u.1.val*(L+q) + d u.1 + u.2.val
  have gap (u : Fin (m+1) × Fin q) : pos u < (u.1.val+1)*(L+q) := by
    unfold pos
    rw [Nat.add_mul,one_mul]
    have := hd u.1
    omega
  have bound (u : Fin (m+1) × Fin q) : pos u ≤ b :=
    (gap u).le.trans ((Nat.mul_le_mul_right _ u.1.isLt).trans hb)
  have small (u : Fin (m+1) × Fin q) : shortcut^[pos u] x < 2^(q+h) := by
    unfold pos
    rw [Nat.add_comm _ u.2.val,iterate_add_apply]
    exact tile_dip_tail (hlo u.1) u.2.isLt.le
  let W := (range (b+1)).image (fun i => inputWord (q+h) (shortcut^[i] x))
  let f : Fin (m+1) × Fin q → ↥W := fun u =>
    ⟨inputWord (q+h) (shortcut^[pos u] x),
      mem_image.mpr ⟨pos u,mem_range.mpr (Nat.lt_succ_of_le (bound u)),rfl⟩⟩
  have sep (u v : Fin (m+1) × Fin q) (hlt : u.1.val < v.1.val) : pos u < pos v := by
    apply (gap u).trans_le
    exact (Nat.mul_le_mul_right (L+q) hlt).trans (by unfold pos; omega)
  have hf : Injective f := by
    intro u v he
    have hw : inputWord (q+h) (shortcut^[pos u] x) = inputWord (q+h) (shortcut^[pos v] x) :=
      congrArg Subtype.val he
    have hp := hin _ (bound u) _ (bound v)
      ((inputWord_eq_iff.mp hw).eq_of_lt_of_lt (small u) (small v))
    have he₁ : u.1 = v.1 := by
      apply Fin.ext
      exact le_antisymm (le_of_not_gt (fun h => (sep v u h).ne hp.symm))
        (le_of_not_gt (fun h => (sep u v h).ne hp))
    refine Prod.ext he₁ (Fin.ext ?_)
    unfold pos at hp
    rw [he₁] at hp
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hcard
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hq)) (hcard.trans hc)

end FormalDerivativeCollatz.Coupling
