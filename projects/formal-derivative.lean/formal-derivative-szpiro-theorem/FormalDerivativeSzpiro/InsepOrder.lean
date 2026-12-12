import FormalDerivativeSzpiro.Elliptic

/-! Minimal orders after a power prime to 12. -/
namespace FormalDerivative.Szpiro.Insep

theorem residue (q m : ℤ) (hq : 0 < q) (hp : IsCoprime 12 q) :
    (q*m)%12 ≤ q*(m%12) ∧ ((q*m)%12 = 0 ↔ m%12 = 0) := by
  have hr : (q*m)%12 = (q*(m%12))%12 := by
    conv_lhs => rw [Int.mul_emod]
    conv_rhs => rw [Int.mul_emod,Int.emod_emod]
  constructor
  · rw [hr]
    have hn : 0 ≤ q*(m%12) := mul_nonneg hq.le (Int.emod_nonneg _ (by decide))
    omega
  · constructor
    · intro h
      exact Int.emod_eq_zero_of_dvd (hp.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h))
    · intro h
      simp [hr,h]

/-- The pole part scales exactly. The common part is reduced modulo 12
again, and hence no new reduction type appears. Negative orders are allowed. -/
theorem local_power (q m c : ℤ) (hq : 0 < q) (hp : IsCoprime 12 q) (hmc : m ≤ c) :
    let r := m - 12*(m/12)
    let d := c - 12*(m/12)
    let s := q*m - 12*(q*m/12)
    let D := q*c - 12*(q*m/12)
    D ≤ q*d ∧ orderCharge D s = orderCharge d r ∧ D-s = q*(d-r) := by
  obtain ⟨hr,he⟩ := residue q m hq hp
  have hm := mul_nonneg hq.le (sub_nonneg.mpr hmc)
  have hz : q*(c-m) = 0 ↔ c = m := by simp [hq.ne',sub_eq_zero]
  have a : q*c - 12*(q*m/12) = q*(c-m)+(q*m)%12 := by rw [Int.emod_def]; ring
  have b : c - 12*(m/12) = c-m+m%12 := by rw [Int.emod_def]; ring
  dsimp only
  rw [a,b,← Int.emod_def,← Int.emod_def]
  refine ⟨by rw [mul_add]; exact add_le_add le_rfl hr,?_,by ring⟩
  unfold orderCharge
  have hzero : q*(c-m)+(q*m)%12 = 0 ↔ c-m+m%12 = 0 := by omega
  simp only [hzero,he]

end FormalDerivative.Szpiro.Insep
