import FormalDerivativeRiemann.DedekindFactorialLayers

/-!
# 分层计数给出的逐素数阶乘下界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem factorial_layers_point_le {a : ℤ} (ha : a ≠ 0) {p : ℕ}
    (hp : p.Prime) (b : ℕ) :
    (∑ e ∈ Ico 1 b, if ((p^e:ℕ):ℤ) ∣ a then 1 else 0) ≤ a.natAbs.factorization p := by
  rw [← card_filter]
  have h : ((Ico 1 b).filter fun e => ((p^e:ℕ):ℤ) ∣ a) ⊆
      Ico 1 (a.natAbs.factorization p + 1) := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
    exact mem_Ico.mpr ⟨(mem_Ico.mp he).1,Nat.lt_succ_of_le
      ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mp hd)⟩
  simpa using card_le_card h

theorem sampleProduct_factorial_lower {P : ℤ[X]} {p N : ℕ} (hp : p.Prime)
    (hs : SimpleValuePrime P p) (hn : ∀ k < N, P.eval (k:ℤ) ≠ 0) (S : Finset ℕ) :
    residueRootCount P p * N.factorial.factorization p ≤ (sampleProduct P S N).factorization p := by
  refine (factorial_layers_le hp hs N).trans ?_
  unfold valueHits sampleProduct
  rw [sum_comm,Nat.factorization_prod (fun _ _ => (sampleFactor_pos _ _).ne'),Finset.sum_apply']
  apply sum_le_sum
  intro k hk
  have ha := hn k (mem_range.mp hk)
  rw [sampleFactor,ite_eq_right ha]
  exact factorial_layers_point_le ha hp _

theorem sampleProduct_order_of_no_root {P : ℤ[X]} {p N : ℕ} (hp : p.Prime)
    (hn : residueRootCount P p = 0) (S : Finset ℕ) :
    (sampleProduct P S N).factorization p = 0 := by
  have hv : valueHits P p N = 0 := by
    have h := (valueHits_bounds P hp.pos N).2
    rw [hn,mul_zero] at h
    exact (Nat.eq_zero_of_le_zero h |> Nat.mul_eq_zero.mp).resolve_left hp.ne_zero
  rw [sampleProduct,Nat.factorization_prod (fun _ _ => (sampleFactor_pos _ _).ne'),Finset.sum_apply']
  refine sum_eq_zero fun k hk => ?_
  have h : ¬(p:ℤ) ∣ P.eval (k:ℤ) := by
    intro hd
    have hl := single_le_sum (f := fun j : ℕ => if (p:ℤ) ∣ P.eval (j:ℤ) then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) hk
    unfold valueHits at hv
    rw [hv,ite_eq_left hd] at hl
    omega
  have hne : P.eval (k:ℤ) ≠ 0 := fun he => h (by rw [he]; exact dvd_zero _)
  rw [sampleFactor,ite_eq_right hne]
  apply Nat.factorization_eq_zero_of_not_dvd
  rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at h

end FormalDerivativeRiemann.Dedekind
