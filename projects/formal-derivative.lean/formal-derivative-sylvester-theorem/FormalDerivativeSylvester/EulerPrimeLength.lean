import FormalDerivativeSylvester.EulerAwaySquare

/-!
# A larger prime forced by a prime divisor of the length

For every odd prime t dividing e+1, the length-t block contains
a prime r with t dividing r-1. This is independent of perfection.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A prime divisor of the block either is the length or sees order t. -/
theorem length_order {q t r : ℕ} (hq : q.Prime) (ht : t.Prime) (hr : r.Prime)
    (hd : r ∣ ∑ i ∈ Finset.range t, q^i) :
    (r = t ∧ (q : ZMod r) = 1) ∨ t ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hg := geom_sum_mul_add (q-1) t
  rw [Nat.sub_add_cancel hq.one_lt.le] at hg
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (q : ZMod r)^t = 1 := by
    rw [← Nat.cast_pow, ← hg, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]
  have hn : (q : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow ht.ne_zero] at he
    exact zero_ne_one he
  rcases (Nat.dvd_prime ht).mp (orderOf_dvd_of_pow_eq_one he) with h | h
  · have h1 := orderOf_eq_one_iff.mp h
    have ht0 : (t : ZMod r) = 0 := by
      rw [Nat.cast_sum] at hz
      simpa [h1] using hz
    exact Or.inl ⟨(Nat.prime_dvd_prime_iff_eq hr ht).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ht0),h1⟩
  · exact Or.inr (h ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn))

/-- An odd prime length contributes precisely one copy of itself if
the base is one modulo the length. -/
theorem length_order_self {q t : ℕ} (hq : q.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (h1 : (q : ZMod t) = 1) :
    (∑ i ∈ Finset.range t, q^i).factorization t = 1 := by
  let : Fact t.Prime := ⟨ht⟩
  have hd : t ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.one_lt.le, Nat.cast_one, h1, sub_self]
  have hn : ¬ t ∣ q := by
    intro h
    exact one_ne_zero (h1.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have hl := Nat.multiplicity_pow_sub_pow (ht.odd_of_ne_two ht2) hq.one_lt hd hn ht.ne_zero
  have hpos : 0 < ∑ i ∈ Finset.range t, q^i :=
    Finset.sum_pos (fun i _ => pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr ht.pos⟩
  rw [one_pow, ← Nat.factorization_def _ ht, ← Nat.factorization_def _ ht,
    ← Nat.factorization_def _ ht, ht.factorization_self,
    ← geom_sum_mul_of_one_le hq.one_lt.le,
    Nat.factorization_mul hpos.ne' (Nat.sub_pos_of_lt hq.one_lt).ne', Finsupp.add_apply] at hl
  omega

theorem prime_length_witness {q e t : ℕ} (hq : q.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (hdiv : t ∣ e+1) : ∃ r : ℕ, r.Prime ∧ t ∣ r-1 ∧ t < r ∧ r ∣ sigma 1 (q^e) := by
  let B := ∑ i ∈ Finset.range t, q^i
  have hbig : t < B := by
    have ht1 := ht.one_lt
    have h : (∑ _i ∈ Finset.range t, (1 : ℕ)) < B := by
      refine Finset.sum_lt_sum (fun i _ => Nat.one_le_pow i q hq.pos)
        ⟨1,Finset.mem_range.mpr ht1,by simpa using hq.one_lt⟩
    simpa using h
  have hB : B ≠ 0 := by omega
  have hx : ∃ r : ℕ, r.Prime ∧ r ∣ B ∧ r ≠ t := by
    by_contra! hn
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by have := ht.one_lt; omega)
    have he := hn r hr hrd
    subst r
    have h1 := (length_order hq ht ht hrd).resolve_right
      (fun h => (Nat.sub_lt ht.pos (show 0 < 1 by decide)).not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt ht.one_lt) h))
    have hl : B.factorization t = 1 := length_order_self hq ht ht2 h1.2
    have hs : B.primeFactors = {t} := by
      ext u
      rw [Finset.mem_singleton]
      exact ⟨fun hu => hn u (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu),
        fun h => h.symm ▸ Nat.mem_primeFactors.mpr ⟨ht,hrd,hB⟩⟩
    have hprod := Nat.prod_primeFactors_pow_factorization hB
    rw [hs, Finset.prod_singleton, hl, pow_one] at hprod
    exact hbig.ne hprod.symm
  obtain ⟨r,hr,hrd,hne⟩ := hx
  have h := (length_order hq ht hr hrd).resolve_left (fun he => hne he.1)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h
  exact ⟨r,hr,h,by omega,dvd_trans hrd (length_block hq hdiv)⟩

end FormalDerivativeSylvester.EulerSupplier
