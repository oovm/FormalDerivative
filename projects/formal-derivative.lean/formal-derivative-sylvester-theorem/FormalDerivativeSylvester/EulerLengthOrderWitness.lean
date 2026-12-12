import FormalDerivativeSylvester.EulerLengthShape

/-!
# Distinct orders in the two blocks of a prime square length

The base of the second block is a composite number. The argument
only needs the base to exceed one.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem row_order_witness {x t : ℕ} (hx : 1 < x) (ht : t.Prime) (ht2 : t ≠ 2) :
    ∃ u : ℕ, u.Prime ∧ u ∣ rowSum x t ∧ orderOf (x : ZMod u) = t ∧ t ∣ u-1 := by
  have hbig : t < rowSum x t := by
    have h : (∑ _i ∈ Finset.range t, (1 : ℕ)) < rowSum x t := by
      refine Finset.sum_lt_sum (fun i _ => Nat.one_le_pow i x (by omega))
        ⟨1,Finset.mem_range.mpr ht.one_lt,by simpa using hx⟩
    simpa using h
  have h0 : rowSum x t ≠ 0 := by omega
  have hpow : ∀ r : ℕ, r ∣ rowSum x t → (x : ZMod r)^t = 1 := by
    intro r hr
    have hg := geom_sum_mul_add (x-1) t
    rw [Nat.sub_add_cancel hx.le] at hg
    unfold rowSum at hr
    rw [← Nat.cast_pow,← hg,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hr,zero_mul,zero_add,Nat.cast_one]
  have hex : ∃ u : ℕ, u.Prime ∧ u ∣ rowSum x t ∧ u ≠ t := by
    by_contra! hn
    have hs : (rowSum x t).primeFactors = {t} := by
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show rowSum x t ≠ 1 by have := ht.one_lt; omega)
      have htd : t ∣ rowSum x t := (hn r hr hd) ▸ hd
      ext u
      rw [Finset.mem_singleton]
      exact ⟨fun hu => hn u (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu),
        fun h => h.symm ▸ Nat.mem_primeFactors.mpr ⟨ht,htd,h0⟩⟩
    let : Fact t.Prime := ⟨ht⟩
    have hd := Nat.dvd_of_mem_primeFactors (show t ∈ (rowSum x t).primeFactors by simp [hs])
    have h1 := hpow t hd
    rw [ZMod.pow_card] at h1
    have hx1 : t ∣ x-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hx.le,Nat.cast_one,h1,sub_self]
    have hn0 : ¬ t ∣ x := by
      intro h
      exact one_ne_zero (h1.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
    have hl := Nat.multiplicity_pow_sub_pow (ht.odd_of_ne_two ht2) hx hx1 hn0 ht.ne_zero
    have hg : rowSum x t * (x-1) = x^t-1 := geom_sum_mul_of_one_le hx.le t
    rw [one_pow, ← Nat.factorization_def _ ht, ← Nat.factorization_def _ ht,
      ← Nat.factorization_def _ ht, ht.factorization_self,← hg,
      Nat.factorization_mul h0 (Nat.sub_pos_of_lt hx).ne',Finsupp.add_apply] at hl
    have he := Nat.prod_primeFactors_pow_factorization h0
    rw [hs,Finset.prod_singleton,show (rowSum x t).factorization t = 1 by omega,pow_one] at he
    exact hbig.ne he.symm
  obtain ⟨u,hu,hd,hne⟩ := hex
  let : Fact u.Prime := ⟨hu⟩
  have he := hpow u hd
  have hz : (x : ZMod u) ≠ 0 := by
    intro h
    rw [h,zero_pow ht.ne_zero] at he
    exact zero_ne_one he
  have hord := ((Nat.dvd_prime ht).mp (orderOf_dvd_of_pow_eq_one he)).resolve_left (by
    intro ho
    have h1 := orderOf_eq_one_iff.mp ho
    unfold rowSum at hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum] at hd
    have htu : u ∣ t := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [h1] using hd)
    exact hne ((Nat.prime_dvd_prime_iff_eq hu ht).mp htu))
  exact ⟨u,hu,hd,hord,hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)⟩

theorem square_row_orders {q t : ℕ} (hq : 1 < q) (ht : t.Prime) (ht2 : t ≠ 2) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ rowSum q (t^2) ∧ v ∣ rowSum q (t^2) ∧
      orderOf (q : ZMod u) = t ∧ orderOf (q : ZMod v) = t^2 ∧ t ∣ u-1 ∧ t^2 ∣ v-1 := by
  obtain ⟨u,hu,hd,hou,hut⟩ := row_order_witness hq ht ht2
  obtain ⟨v,hv,hvD,hov,_⟩ := row_order_witness (one_lt_pow₀ hq ht.ne_zero) ht ht2
  let : Fact v.Prime := ⟨hv⟩
  rw [Nat.cast_pow] at hov
  have he : (q : ZMod v)^(t^2) = 1 := by
    rw [sq,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hov)
  have hn : ¬ orderOf (q : ZMod v) ∣ t := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one.mp h, orderOf_one] at hov
    exact ht.ne_one hov.symm
  obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow ht).mp (orderOf_dvd_of_pow_eq_one he)
  have hi2 : i = 2 := by
    by_contra h
    exact hn (by rw [hi']; simpa using pow_dvd_pow t (by omega : i ≤ 1))
  have hvord : orderOf (q : ZMod v) = t^2 := by rwa [hi2] at hi'
  have hne : u ≠ v := by
    rintro rfl
    exact hn (by rw [hou])
  have hz : (q : ZMod v) ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero 2 ht.ne_zero)] at he
    exact zero_ne_one he
  refine ⟨u,v,hu,hv,hne,?_,?_,hou,hvord,hut,?_⟩
  · rw [sq,rowSplit hq]; exact dvd_mul_of_dvd_left hd _
  · rw [sq,rowSplit hq]; exact dvd_mul_of_dvd_right hvD _
  · rw [← hvord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)

end FormalDerivativeSylvester.EulerSupplier
