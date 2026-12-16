import FormalDerivativeCollatz.CoupledBandOrder

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {P : ℕ → Prop} {m M : ℕ}

/-- A positive common length would force a power of three to be seven
    modulo eight. -/
theorem band_power_gap (k p w : ℕ) (he : 4*2^k*w = 3*3^p*w+1) : k = 0 := by
  have hl : 3*3^p ≤ 4*2^k := by
    by_contra! hh
    have := Nat.mul_le_mul_right w hh.le
    omega
  have hd : (4*2^k - 3*3^p)*w = 1 := by
    rw [Nat.sub_mul]
    omega
  have h₁ : 4*2^k - 3*3^p = 1 := by
    have hh : 4*2^k - 3*3^p ∣ 1 := ⟨w,hd.symm⟩
    exact le_antisymm (Nat.le_of_dvd (by decide) hh) (Nat.pos_of_dvd_of_pos hh (by decide))
  have hp : 3^p % 8 = 1 ∨ 3^p % 8 = 3 := by
    clear he hl hd h₁
    induction p with
    | zero => norm_num
    | succ p ih => rw [pow_succ]; omega
  cases k with
  | zero => rfl
  | succ k => rw [pow_succ] at h₁; omega

/-- Neighbors must eventually have different parity, since a common
    prefix forces congruence modulo the full binary length. -/
theorem band_first_split (h : TernaryBand P m M) {u v : ℕ}
    (hn : BandNeighbors P u v) :
    ∃ k : ℕ, (∀ j < k, shortcut^[j] u % 2 = shortcut^[j] v % 2) ∧
      3*shortcut^[k] u+1 = 2*M ∧ shortcut^[k] v = 2*m := by
  classical
  have hex : ∃ j : ℕ, shortcut^[j] u % 2 ≠ shortcut^[j] v % 2 := by
    by_contra! he
    have hv : v < 2^v := Nat.lt_two_pow_self
    exact hn.2.2.1.ne ((parity_word_mod (k := v) (fun j _ => he j)).eq_of_lt_of_lt
      (hn.2.2.1.trans hv) hv)
  let k := Nat.find hex
  have hw (j : ℕ) (hj : j < k) : shortcut^[j] u % 2 = shortcut^[j] v % 2 :=
    not_not.mp (Nat.find_min hex hj)
  have aux (i : ℕ) (hi : i ≤ k) : BandNeighbors P (shortcut^[i] u) (shortcut^[i] v) := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact band_neighbors_step h (ih (by omega)) (hw i hi)
  exact ⟨k,hw,band_neighbors_split h (aux k le_rfl) (Nat.find_spec hex)⟩

/-- A nonempty positive invariant set inside a closed factor-three
    interval is exactly the unit cycle. -/
theorem band_unit (h : TernaryBand P m M) : m = 1 ∧ M = 2 := by
  obtain ⟨hn,hu,hv⟩ := band_extreme_images h
  obtain ⟨k,hw,ha,hb⟩ := band_first_split h hn
  have hl := hn.2.2.1
  obtain ⟨w,hw'⟩ := (Nat.modEq_iff_dvd' hl.le).mp (parity_word_mod hw)
  have hd : shortcut m = shortcut M + 2^k*w := by omega
  obtain ⟨hp,hf⟩ := fine_same_word hw
  have h₁ := fine_affine k (shortcut M)
  have h₂ := fine_affine k (shortcut m)
  rw [← hp,← hf] at h₂
  have hs : shortcut^[k] (shortcut m) =
      shortcut^[k] (shortcut M) + 3^oddSteps k (shortcut M)*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^k by positivity)
    rw [h₂,mul_add,h₁]
    conv_lhs => rw [hd]
    ring
  have hk := band_power_gap k (oddSteps k (shortcut M)) w (by
    rw [mul_assoc 4,mul_assoc 3]
    omega)
  subst k
  simp only [iterate_zero_apply] at ha hb
  omega

end FormalDerivativeCollatz.Coupling
