import FormalDerivativeCollatz.MarkedPrefix

/-! A repeated word with two different next exponents certifies a large
integer input, without any hypothesis on the infinite continuation. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem cut_realization {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    {n i r s : ℕ} (hn : Odd n) (h : Realizes (branchBlock a i (r+s)) n) :
    Realizes (branchBlock a i r) n ∧ ∃ m : ℕ, Odd m ∧
      Realizes (branchBlock a (i+r) s) m ∧ 2^r*(m+1) ≤ 3^r*(n+1) := by
  induction r generalizing i n with
  | zero =>
    rw [zero_add] at h
    exact ⟨trivial,n,hn,by simpa using h,by simp⟩
  | succ r ih =>
    rw [Nat.succ_add,branchBlock,realizes_cons] at h
    obtain ⟨hd,ho,ht⟩ := h
    let y := (3*n+1)/2^a i
    obtain ⟨hp,m,hm,hq,hu⟩ := ih ho ht
    rw [branchBlock,realizes_cons]
    refine ⟨⟨hd,ho,hp⟩,m,hm,?_,?_⟩
    · rw [show i+r.succ = i+1+r by omega]; exact hq
    · have hy : 2^a i*y = 3*n+1 := Nat.mul_div_cancel' hd
      have hh := Nat.mul_le_mul_right y (Nat.le_self_pow (ha i).ne' 2)
      have hstep : 2*(y+1) ≤ 3*(n+1) := by omega
      calc
        _ = 2*(2^r*(m+1)) := by rw [pow_succ',mul_assoc]
        _ ≤ 2*(3^r*(y+1)) := Nat.mul_le_mul_left 2 hu
        _ = 3^r*(2*(y+1)) := by ac_rfl
        _ ≤ 3^r*(3*(n+1)) := Nat.mul_le_mul_left _ hstep
        _ = _ := by rw [pow_succ,mul_assoc]

private theorem last_unique {w : List ℕ} {n b d : ℕ}
    (h : Realizes (w ++ [b]) n) (g : Realizes (w ++ [d]) n) : b = d := by
  induction w generalizing n with
  | cons t w ih =>
    simp only [List.cons_append,realizes_cons] at h g
    exact ih h.2.2 g.2.2
  | nil =>
    have ord (j : ℕ) (hj : Realizes [j] n) : (3*n+1).factorization 2 = j := by
      rw [realizes_cons] at hj
      let y := (3*n+1)/2^j
      have hy : y%2 = 1 := Nat.odd_iff.mp hj.2.1
      have he : 3*n+1 = 2^j*y := (Nat.mul_div_cancel' hj.1).symm
      rw [he,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
        Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ y),add_zero]
    exact (ord b h).symm.trans (ord d g)

private theorem drop_last_realization {w : List ℕ} {n b : ℕ}
    (h : Realizes (w ++ [b]) n) : Realizes w n := by
  induction w generalizing n with
  | nil => trivial
  | cons t w ih =>
    rw [List.cons_append,realizes_cons] at h
    exact (realizes_cons _ _ _).mpr ⟨h.1,h.2.1,ih h.2.2⟩

theorem finite_fork_height {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    {n r : ℕ} (hn : Odd n) (hr : 0 < r)
    (h : Realizes (branchBlock a 0 ((r+1)+(r+1))) n)
    (he : ∀ t < r, a t = a (r+1+t)) (hd : a r ≠ a (r+1+r)) :
    2^(r+1) * 2^((branchBlock a 0 r).sum+1) < 3^(r+1)*(n+1) := by
  have hw (j : ℕ) (hj : j ≤ r) : branchBlock a 0 j = branchBlock a (r+1) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [branchBlock_snoc,branchBlock_snoc,zero_add,ih (by omega),he j (by omega)]
  obtain ⟨hl,m,_,hg,hu⟩ := cut_realization ha hn h
  rw [branchBlock_snoc,zero_add] at hl
  rw [zero_add,branchBlock_snoc,← hw r le_rfl] at hg
  have hne : n ≠ m := by
    rintro rfl
    exact hd (last_unique hl hg)
  have h₁ := drop_last_realization hl
  have h₂ := drop_last_realization hg
  have hnot : branchBlock a 0 r ≠ [] := by
    intro e; have hh := branchBlock_length a 0 r; rw [e,List.length_nil] at hh; omega
  obtain ⟨_,_,_,hc⟩ := realizes_class hnot (realizes_pos_of_odd _ _ hn h₁)
  have hm := ((hc _).mp h₁).trans ((hc _).mp h₂).symm
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hh := hm.add_le_of_lt hlt
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) hu
  · have hh := hm.symm.add_le_of_lt hlt
    have hp := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (r+1)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : 2^((branchBlock a 0 r).sum+1) < n+1)
      (Nat.two_pow_pos _)) (Nat.mul_le_mul_right _ hp)

end FormalDerivativeCollatz
