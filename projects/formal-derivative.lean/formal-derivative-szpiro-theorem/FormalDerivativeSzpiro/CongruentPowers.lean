import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Simultaneous control of one real ratio and one finite congruence. -/
namespace FormalDerivative.Szpiro.Endpoint

/-- Reduce the mantissas of 1,3,…,3^q modulo q. Two must coincide.
Their quotient has controlled size and is 1 modulo q. -/
theorem congruent_powers {q : ℕ} (hq : 0 < q)
    (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m ≤ q ∧
      2^n < 2*3^m ∧ 3^m < 2*2^n ∧ q ∣ ((2:ℤ)^n - 3^m).natAbs := by
  let : NeZero q := ⟨hq.ne'⟩
  let a (i : ℕ) := Nat.log 2 (3^i)
  have lo (i : ℕ) : 2^(a i) ≤ 3^i := Nat.pow_log_le_self _ (by positivity)
  have hi (i : ℕ) : 3^i < 2^(a i)*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let u := ZMod.unitOfCoprime 2 h2
  let v := ZMod.unitOfCoprime 3 h3
  let f (i : ℕ) := v^i / u^(a i)
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ q ∧ f i = f j := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (q+1) => (f i : ZMod q)) (by simp [ZMod.card])
    have eq : f i = f j := Units.ext he
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,eq⟩
    · exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,eq.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := pair
  have ha : a i < a j := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ]
    exact (Nat.mul_le_mul (lo i) (by decide : 2 ≤ 3)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hij)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le ha.le
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hij.le
  refine ⟨n,m,by omega,by omega,by omega,?_,?_,?_⟩
  · have h := (lo j).trans_lt (show 3^j < 2^(a i)*2*3^m by
      rw [hm,pow_add]
      exact Nat.mul_lt_mul_of_pos_right (hi i) (by positivity))
    rw [hn,pow_add,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := lt_of_le_of_lt (show 2^(a i)*3^m ≤ 3^j by
      rw [hm,pow_add]
      exact Nat.mul_le_mul_right _ (lo i)) (hi j)
    rw [hn,pow_add,mul_assoc,mul_comm (2^n)] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have huv : u^n = v^m := by
      unfold f at he
      rw [hn,hm,pow_add,pow_add,mul_div_mul_comm] at he
      exact (div_eq_one.mp (mul_left_cancel (he.symm.trans (mul_one _).symm))).symm
    have eq := congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) huv
    simp only [u,v,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime] at eq
    have hd : (q:ℤ) ∣ (2:ℤ)^n - 3^m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (by simpa using eq)
    simpa using Int.natAbs_dvd_natAbs.mpr hd

end FormalDerivative.Szpiro.Endpoint
