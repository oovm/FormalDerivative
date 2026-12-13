import FormalDerivativeRiemann.DedekindPolynomialCriterion

/-!
# 连续整数取值的整除读数：一个完整周期与剩余段
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def valueHits (P : ℤ[X]) (p N : ℕ) : ℕ :=
  ∑ k ∈ range N, if (p:ℤ) ∣ P.eval (k:ℤ) then 1 else 0

theorem value_dvd_iff_root (P : ℤ[X]) (p k : ℕ) :
    (p:ℤ) ∣ P.eval (k:ℤ) ↔ (P.map (Int.castRingHom (ZMod p))).eval (k:ZMod p) = 0 := by
  have h := Polynomial.eval₂_at_apply (p := P) (Int.castRingHom (ZMod p)) (k:ℤ)
  rw [Polynomial.eval₂_eq_eval_map] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [map_natCast,Int.coe_castRingHom] using (congrArg (· = 0) h.symm).to_iff

theorem valueHits_period (P : ℤ[X]) {p : ℕ} (hp : 0 < p) :
    valueHits P p p = residueRootCount P p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [valueHits,residueRootCount,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  refine sum_bij (fun k _ => (k:ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val he
  · exact fun y _ => ⟨y.val,mem_range.mpr y.val_lt,y.natCast_zmod_val⟩
  · intro k _
    simp only [value_dvd_iff_root]

theorem valueHits_add_period (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    valueHits P p (p+N) = residueRootCount P p + valueHits P p N := by
  rw [← valueHits_period P hp]
  unfold valueHits
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [value_dvd_iff_root]
  simp only [Nat.cast_add,ZMod.natCast_self,zero_add]

theorem valueHits_split (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    valueHits P p N = N / p * residueRootCount P p + valueHits P p (N % p) := by
  have h (q r : ℕ) : valueHits P p (p*q+r) =
      q * residueRootCount P p + valueHits P p r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show p*(q+1)+r = p+(p*q+r) by ring,valueHits_add_period P hp,ih]
      ring
  simpa only [Nat.div_add_mod] using h (N/p) (N%p)

end FormalDerivativeRiemann.Dedekind
