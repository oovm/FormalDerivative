import FormalDerivativeCollatz.CoupledMergeOrbits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A point with no larger partner in the next L positions of its own residue
    class is the last point in its cell. -/
def loneRows (S : Finset ℕ) (Q L : ℕ) : Finset ℕ :=
  S.filter (fun x => ∀ d ∈ range L, 0 < d → x+Q*d ∉ S)

theorem loneRows_card (S : Finset ℕ) (Q L C : ℕ) (hq : 0 < Q) (hl : 0 < L)
    (hs : ∀ x ∈ S, x < Q*(L*C)) : (loneRows S Q L).card ≤ Q*C := by
  let f := fun x : ℕ => (x%Q,x/Q/L)
  have hlt (x y : ℕ) (hx : x ∈ loneRows S Q L) (hy : y ∈ S)
      (he : f x = f y) (hxy : x < y) : False := by
    obtain ⟨er,ec⟩ := Prod.mk.inj he
    have heq := Nat.div_add_mod x Q
    have hey := Nat.div_add_mod y Q
    rw [er] at heq
    have hdiv : x/Q < y/Q := by
      by_contra! h
      have := Nat.mul_le_mul_left Q h
      omega
    have hec := Nat.div_add_mod (x/Q) L
    rw [ec] at hec
    have hec' := Nat.div_add_mod (y/Q) L
    have hmod := Nat.mod_lt (y/Q) hl
    have hd : y/Q-x/Q < L := by omega
    have he' : x+Q*(y/Q-x/Q) = y := by rw [Nat.mul_sub]; omega
    exact (mem_filter.mp hx).2 _ (mem_range.mpr hd) (by omega) (by rwa [he'])
  have hin : Set.InjOn f ↑(loneRows S Q L) := by
    intro x hx y hy e
    rcases lt_trichotomy x y with h|h|h
    · exact (hlt x y hx (mem_filter.mp hy).1 e h).elim
    · exact h
    · exact (hlt y x hy (mem_filter.mp hx).1 e.symm h).elim
  have hm : Set.MapsTo f ↑(loneRows S Q L) ↑(range Q ×ˢ range C) := by
    intro x hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul hl,Nat.div_lt_iff_lt_mul hq,mul_comm C,mul_comm _ Q]
    exact hs x (mem_filter.mp hx).1
  simpa using card_le_card_of_injOn f hm hin

theorem same_gap_slopes (S : Finset ℕ) (k L C t : ℕ) (hl : 0 < L)
    (hs : ∀ x ∈ S, x < 2^k*(L*C))
    (hbig : 2^k*C + L*((k+1)^2)*t < S.card) :
    ∃ d i j : ℕ, ∃ A ⊆ S, 0 < d ∧ d < L ∧ t < A.card ∧
      ∀ x ∈ A, x+2^k*d ∈ S ∧ oddSteps k x = i ∧ oddSteps k (9*x-1) = j := by
  let U := S \ loneRows S (2^k) L
  have hu : L*((k+1)^2)*t < U.card := by
    have h := loneRows_card S (2^k) L C (by positivity) hl hs
    have ha := card_sdiff_add_card_eq_card
      (show loneRows S (2^k) L ⊆ S from filter_subset _ _)
    unfold U
    omega
  have hex (x : ℕ) (hx : x ∈ U) : ∃ d ∈ range L, 0 < d ∧ x+2^k*d ∈ S := by
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    simp only [loneRows,mem_filter,hx,true_and] at h
    push Not at h
    exact h
  choose! g hg using hex
  let f := fun x => (g x,oddSteps k x,oddSteps k (9*x-1))
  let V := range L ×ˢ range (k+1) ×ˢ range (k+1)
  have ho (x : ℕ) : oddSteps k x < k+1 := by
    suffices ∀ l, oddSteps l x ≤ l from Nat.lt_succ_of_le (this k)
    intro l
    induction l with
    | zero => simp [oddSteps]
    | succ l ih => rw [oddSteps_succ]; omega
  have hm : Set.MapsTo f ↑U ↑V := fun x hx =>
    mem_product.mpr ⟨(hg x hx).1,mem_product.mpr ⟨mem_range.mpr (ho _),mem_range.mpr (ho _)⟩⟩
  have hex' : ∃ w ∈ V, t < (U.filter (fun x => f x = w)).card := by
    by_contra! h
    have hle := sum_le_card_nsmul V (fun w => (U.filter (fun x => f x = w)).card) t h
    rw [← card_eq_sum_card_fiberwise hm] at hle
    simp only [V,card_product,card_range,smul_eq_mul,← sq] at hle
    exact (not_lt.mpr hle) hu
  obtain ⟨⟨d,i,j⟩,_,ht⟩ := hex'
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le t |>.trans_lt ht)
  obtain ⟨hxu,hxe⟩ := mem_filter.mp hx
  have he : g x = d := (Prod.mk.inj hxe).1
  obtain ⟨hd,hpos,_⟩ := hg x hxu
  rw [he] at hd hpos
  refine ⟨d,i,j,_,fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1,
    hpos,mem_range.mp hd,ht,?_⟩
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨hd,he⟩ := Prod.mk.inj he
  exact ⟨hd ▸ (hg y hy).2.2,Prod.mk.inj he⟩

end FormalDerivativeCollatz.Coupling
