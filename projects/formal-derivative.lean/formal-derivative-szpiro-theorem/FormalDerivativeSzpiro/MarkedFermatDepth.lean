import FormalDerivativeSzpiro.MarkedResiduePeriod

/-! At a new prime-degree contact, the whole depth is already present
in the local Fermat difference. The quotient of the periods is a unit. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def fermatDepth (P : Place K) (x : K) : ℤ :=
  ord P (x^residuePeriod P - 1)

theorem residuePeriod_factor_unit (P : Place K) {m n : ℕ}
    (he : residuePeriod P = n*m) : P.valuation K (m:K) = 1 := by
  have ht := residuePeriod_unit P
  rw [he,Nat.cast_mul,map_mul] at ht
  exact le_antisymm (power_nat_integral P m)
    (ht.symm.trans_le (mul_le_of_le_one_left zero_le (power_nat_integral P n)))

theorem residuePeriod_exact (P : Place K) {x : K} {n : ℕ}
    (hd : n ∣ residuePeriod P) (h1 : x^n ≠ 1) (hc : 0 < ord P (x^n-1)) :
    fermatDepth P x = ord P (x^n-1) := by
  obtain ⟨m,hm⟩ := hd
  rw [fermatDepth,hm,pow_mul]
  exact contact_unit_degree h1 hc (residuePeriod_factor_unit P hm)

theorem new_prime_fermat_depth (P : Place K) {x : K} {n : ℕ}
    (hp : n.Prime) (h1 : x^n ≠ 1) (hx : P.valuation K x = 1)
    (ht : P.valuation K (1-x) = 1) (hg : 0 < ord P (powerSum x n)) :
    n ∣ residuePeriod P ∧ ord P (powerSum x n) = fermatDepth P x := by
  let v := P.valuation K
  have he : v (1-x^n) = v (powerSum x n) := by
    rw [powerSum_factor,map_mul,ht,one_mul]
  have hv : v (1-x^n) < 1 := he.trans_lt ((depth_pos_iff P (powerSum_ne_zero h1)).mp hg)
  have hd : n ∣ residuePeriod P := by
    by_contra h
    rcases power_contact_coprime P hx ht (hp.coprime_iff_not_dvd.mpr h) with ha|ha
    · exact hv.ne ha
    · exact (residuePeriod_contact P hx).ne ha
  have ho : ord P (x^n-1) = ord P (powerSum x n) := by
    unfold ord
    rw [v.map_sub_swap,he]
  exact ⟨hd,ho.symm.trans (residuePeriod_exact P hd h1 (ho.symm ▸ hg)).symm⟩

theorem fermat_depth_at_one (P : Place K) {x : K} (hx : x ≠ 1)
    (ht : 0 < ord P (x-1)) : fermatDepth P x = ord P (x-1) := by
  exact contact_unit_degree hx ht (residuePeriod_unit P)

theorem fermat_depth_at_zero (P : Place K) {x : K} (hx : x ≠ 0)
    (ht : 0 < ord P x) : fermatDepth P (1-x) = ord P x := by
  have he : ord P (1-x-1) = ord P x := by
    rw [show 1-x-1 = -x by ring]
    simp [ord]
  exact (fermat_depth_at_one P (by simpa using hx : 1-x ≠ 1) (he.symm ▸ ht)).trans he

end FormalDerivative.Szpiro.FieldProfile.Line
