import FormalDerivativeSzpiro.MarkedPrimeTower
import FormalDerivativeSzpiro.FieldCastLocal

/-! Extract only the residue-characteristic part of an arbitrary degree.
Above the critical depth this gives the exact lifting formula for every degree. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

variable {P : Place K} {x : K} {p n : ℕ}

theorem contact_unit_degree (hx : x ≠ 1) (ht : 0 < ord P (x-1))
    (hu : P.valuation K (n:K) = 1) :
    ord P (x^n-1) = ord P (x-1) := by
  let v := P.valuation K
  have ha := (depth_pos_iff P (sub_ne_zero.mpr hx)).mp ht
  have hv : v x = 1 := (v.map_eq_of_sub_lt (by rw [map_one]; exact ha : v (x-1) < v 1)).trans
    (map_one _)
  have hb : v (1-x) < 1 := by rw [v.map_sub_swap]; exact ha
  have hg : v (powerSum x n) = 1 := by
    refine (v.map_eq_of_sub_lt ?_).trans hu
    rw [hu]
    exact powerSum_reduces_to_degree P hv hb n
  unfold ord
  rw [v.map_sub_swap (x^n) 1,powerSum_factor,map_mul,hg,mul_one,v.map_sub_swap 1 x]

theorem contact_degree_part (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1)) (hn : 0 < n) :
    ∃ k m : ℕ, n = p^k*m ∧ ¬p ∣ m ∧ ord P (n:K) = k*ord P (p:K) ∧
      ord P (x^n-1) = towerDepth P x p k := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hc := cast_coprime P (Int.natCast_ne_zero.mpr hp.ne_zero)
    (Int.natCast_ne_zero.mpr hm0) (hp.coprime_iff_not_dvd.mpr hm).isCoprime
  simp only [Int.natAbs_natCast] at hc
  have ho := hc.resolve_left he.ne'
  have hu : P.valuation K (m:K) = 1 := by
    rw [ord_spec P (Nat.cast_ne_zero.mpr hm0),ho,neg_zero,WithZero.exp_zero]
  refine ⟨k,m,rfl,hm,?_,?_⟩
  · have hp0 : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Nat.cast_mul,Nat.cast_pow,ord_mul P (pow_ne_zero k hp0) (Nat.cast_ne_zero.mpr hm0),
      ord_pow P hp0,ho,add_zero]
  · have hg := (tower_depth_growth hp he hh h0 k).1
    have ht : 0 < towerDepth P x p k := by omega
    rw [pow_mul]
    exact contact_unit_degree (positive_height_power_ne_one hh (pow_pos hp.pos k)) ht hu

theorem deep_power_contact (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1))
    (hdeep : ord P (p:K) < ((p:ℤ)-1)*ord P (x-1)) (hn : 0 < n) :
    ord P (x^n-1) = ord P (x-1) + ord P (n:K) := by
  obtain ⟨k,_,_,_,ho,ht⟩ := contact_degree_part hp he hh h0 hn
  have hbase : towerDepth P x p 0 = ord P (x-1) := by simp [towerDepth]
  rw [ht,ho,← hbase]
  simpa only [zero_add] using tower_linear_tail hp he hh h0 (k := 0) (by rwa [hbase]) k

theorem stable_tower_from_ramification (hp : p.Prime) (he : 0 < ord P (p:K))
    (hh : 0 < logHeight₁ x) (h0 : 0 < ord P (x-1)) (j : ℕ) :
    let k := (ord P (p:K)).toNat
    towerDepth P x p (k+j) = towerDepth P x p k + j*ord P (p:K) := by
  dsimp only
  apply tower_linear_tail hp he hh h0
  have ht := (tower_depth_growth hp he hh h0 (ord P (p:K)).toNat).1
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  apply lt_of_lt_of_le (show ord P (p:K) < towerDepth P x p (ord P (p:K)).toNat by omega)
  exact le_mul_of_one_le_left (by omega) (by omega)

end FormalDerivative.Szpiro.FieldProfile.Line
