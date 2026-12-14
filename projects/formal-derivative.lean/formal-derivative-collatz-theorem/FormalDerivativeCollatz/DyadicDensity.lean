import FormalDerivativeCollatz.DyadicSection

/-! Pack q labels per selected point into disjoint dilates of the
dyadic blocks. This gives an ordinary density estimate for every cutoff. -/

namespace FormalDerivativeCollatz

open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def dyadicSample (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter DyadicSection

private def pack (q n j : ℕ) : ℕ :=
  13*dyadicBase n + (q*(n-dyadicBase n)+j)

private theorem pack_bounds {n q j : ℕ} (hs : DyadicSection n) (hq : 6 < q)
    (hr : RotationDenominator q) (ht : 2^q*q^2 ≤ n) (hj : j < q) :
    13*dyadicBase n ≤ pack q n j ∧ pack q n j < 26*dyadicBase n := by
  have hq' := hr.pos
  have hpow : 2^q ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have hb : q ≤ dyadicBase n := (Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by decide) hlog)
  have := hs.2.2 q hq hr ht
  unfold pack
  omega

private theorem pack_injective {q n m j k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hj : j < q) (hk : k < q)
    (hn' : 13*dyadicBase n ≤ pack q n j ∧ pack q n j < 26*dyadicBase n)
    (hm' : 13*dyadicBase m ≤ pack q m k ∧ pack q m k < 26*dyadicBase m)
    (he : pack q n j = pack q m k) : n = m ∧ j = k := by
  have hb : dyadicBase n = dyadicBase m := by
    rcases lt_trichotomy (Nat.log 2 n) (Nat.log 2 m) with h|h|h
    · have hh : 2*dyadicBase n ≤ dyadicBase m := by
        unfold dyadicBase
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) h
      omega
    · simp [dyadicBase,h]
    · have hh : 2*dyadicBase m ≤ dyadicBase n := by
        unfold dyadicBase
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) h
      omega
  unfold pack at he
  rw [hb] at he
  have hd := Nat.add_left_cancel he
  have he' := congrArg (fun t : ℕ => t%q) hd
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at he'
  rw [he'] at hd
  have hh := Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (Nat.add_right_cancel hd)
  have := dyadic_bounds hn
  have := dyadic_bounds hm
  omega

theorem dyadic_sample_bound {q : ℕ} (hq : 6 < q) (hr : RotationDenominator q) (N : ℕ) :
    q*(dyadicSample N).card ≤ q*(2^q*q^2)+26*N := by
  classical
  let B := 2^q*q^2
  let S := (dyadicSample N).filter fun n => B ≤ n
  have hsmall : (dyadicSample N).card ≤ B+S.card := by
    have hsub : dyadicSample N ⊆ range B ∪ S := by
      intro n hn
      rcases lt_or_ge n B with h|h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    simpa using (card_le_card hsub).trans (card_union_le _ _)
  have hdata {p : ℕ × ℕ} (hp : p ∈ S ×ˢ range q) :
      0 < p.1 ∧ p.1 < N ∧ p.2 < q ∧
      13*dyadicBase p.1 ≤ pack q p.1 p.2 ∧ pack q p.1 p.2 < 26*dyadicBase p.1 := by
    obtain ⟨hs,hj⟩ := mem_product.mp hp
    obtain ⟨hn,ht⟩ := mem_filter.mp hs
    obtain ⟨hn',hd⟩ := mem_filter.mp (show p.1 ∈ (range N).filter DyadicSection from hn)
    have := Nat.odd_iff.mp hd.1
    exact ⟨by omega,mem_range.mp hn',mem_range.mp hj,pack_bounds hd hq hr ht (mem_range.mp hj)⟩
  have hh : (S ×ˢ range q).card ≤ (range (26*N)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => pack q p.1 p.2)
    · intro p hp
      obtain ⟨hn,hu,_,_,hb⟩ := hdata hp
      have := dyadic_bounds hn
      exact mem_range.mpr (hb.trans_le (Nat.mul_le_mul_left 26 (this.1.trans hu.le)))
    · intro p hp r hr' he
      obtain ⟨hn,_,hj,hb⟩ := hdata hp
      obtain ⟨hm,_,hk,hc⟩ := hdata hr'
      exact Prod.ext_iff.mpr (pack_injective hn hm hj hk hb hc he)
  rw [card_product,card_range,card_range,mul_comm] at hh
  refine (Nat.mul_le_mul_left q hsmall).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left hh _

theorem dyadic_section_density_zero :
    Tendsto (fun N : ℕ => ((dyadicSample N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (27/ε)
  obtain ⟨q,hq,hr⟩ := rotation_denominators_unbounded (max 6 M)
  have hqr : (27:ℝ)/ε < q := hM.trans (by exact_mod_cast (show M < q by omega))
  have hqp : (0:ℝ) < q := by exact_mod_cast hr.pos
  refine ⟨q*(2^q*q^2),fun N hN => ?_⟩
  have hpos : 0 < N := lt_of_lt_of_le (by have := hr.pos; positivity) hN
  have hb := dyadic_sample_bound (by omega : 6 < q) hr N
  have hh : (q:ℝ)*(dyadicSample N).card ≤ 27*N := by
    exact_mod_cast (show q*(dyadicSample N).card ≤ 27*N by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (b := 27/(q:ℝ)) ?_ ((div_lt_iff₀ hqp).mpr ?_)
  · rw [div_le_div_iff₀ (by positivity) hqp,mul_comm]
    exact hh
  · rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hqr

end FormalDerivativeCollatz
