import FormalDerivativeCollatz.ScaleEndpoint

/-! The two halves of every parameter block have the same low residues,
but opposite next bits. This yields a permutation in every translated
block, not merely a limit along a sequence of selected blocks. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem next_flip (n r : ℕ) :
    scaleNext (n+2^r) ≡ scaleNext n [MOD 2^r] ∧
    ¬ scaleNext (n+2^r) ≡ scaleNext n [MOD 2^(r+1)] := by
  obtain ⟨u,hu,he⟩ := scale_next_shift n r
  rw [he]
  constructor
  · exact (Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨u,rfl⟩ |>.symm
  · intro hh
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mp hh.symm
    rw [pow_succ,mul_assoc] at hv
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) (Nat.add_left_cancel hv)
    have := Nat.odd_iff.mp hu
    omega

private theorem scale_next_period (n r : ℕ) :
    scaleNext n ≡ scaleNext (n % 2^r) [MOD 2^r] := by
  have shift (i t : ℕ) : scaleNext (i+2^r*t) ≡ scaleNext i [MOD 2^r] := by
    induction t with
    | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
    | succ t ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (next_flip _ _).1.trans ih
  simpa only [Nat.mod_add_div] using shift (n%2^r) (n/2^r)

theorem scale_next_mod_iff (i j r : ℕ) :
    scaleNext i ≡ scaleNext j [MOD 2^r] ↔ i ≡ j [MOD 2^r] := by
  induction r generalizing i j with
  | zero => simp only [Nat.ModEq,pow_zero,Nat.mod_one]
  | succ r ih =>
    constructor
    · intro h
      let a := i % 2^(r+1)
      let b := j % 2^(r+1)
      have ha : a < 2^r*2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
      have hb : b < 2^r*2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
      have ht : scaleNext a ≡ scaleNext b [MOD 2^(r+1)] :=
        (scale_next_period _ _).symm.trans (h.trans (scale_next_period _ _))
      have hab : a ≡ b [MOD 2^r] := (ih _ _).mp
        (ht.of_dvd (pow_dvd_pow 2 (Nat.le_succ r)))
      change a = b
      rcases lt_trichotomy a b with hlt|heq|hgt
      · have he : b = a + 2^r := by
          obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add hlt.le).mp hab
          have hv' : v < 2 := lt_of_not_ge fun hge =>
            hb.not_ge ((Nat.mul_le_mul_left _ hge).trans (by omega))
          rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
          · simp [h0] at hv; omega
          · simpa [h1] using hv
        rw [he] at ht
        exact ((next_flip a r).2 ht.symm).elim
      · exact heq
      · have he : a = b + 2^r := by
          obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add hgt.le).mp hab.symm
          have hv' : v < 2 := lt_of_not_ge fun hge =>
            ha.not_ge ((Nat.mul_le_mul_left _ hge).trans (by omega))
          rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
          · simp [h0] at hv; omega
          · simpa [h1] using hv
        rw [he] at ht
        exact ((next_flip b r).2 ht).elim
    · intro hm
      have hh : i % 2^(r+1) = j % 2^(r+1) := hm
      exact (scale_next_period i _).trans (by rw [hh]; exact (scale_next_period j _).symm)

theorem scale_block_inj (b r : ℕ) :
    Set.InjOn (fun i => scaleNext i % 2^r) (↑(Ico b (b+2^r)) : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hil,hiu⟩ := mem_Ico.mp hi
  obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
  have hm := (scale_next_mod_iff i j r).mp he
  rcases lt_trichotomy i j with h|h|h
  · have := hm.add_le_of_lt h
    omega
  · exact h
  · have := hm.symm.add_le_of_lt h
    omega

theorem scale_block_image (b r : ℕ) :
    (Ico b (b+2^r)).image (fun i => scaleNext i % 2^r) = range (2^r) := by
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  · rw [card_image_of_injOn (scale_block_inj b r),card_range,Nat.card_Ico]
    omega

end FormalDerivativeCollatz
