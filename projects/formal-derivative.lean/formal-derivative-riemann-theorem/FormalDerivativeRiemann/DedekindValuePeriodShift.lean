import FormalDerivativeRiemann.DedekindValueAccounting

/-!
# 平移连续样本，逐点保留窗口内的整除与重数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def hitPeriod (S : Finset ℕ) : ℕ := ∏ p ∈ S with p.Prime, p

def blockPeriod (P : ℤ[X]) (S : Finset ℕ) (N : ℕ) : ℕ :=
  hitPeriod S * ∏ k ∈ range N, max 1 (P.eval (k:ℤ)).natAbs

theorem blockPeriod_pos (P : ℤ[X]) (S : Finset ℕ) (N : ℕ) : 0 < blockPeriod P S N :=
  Nat.mul_pos (prod_pos fun _ hp => (mem_filter.mp hp).2.pos)
    (prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

theorem hitPeriod_dvd {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (h : p.Prime) :
    (p:ℤ) ∣ (hitPeriod S:ℤ) := by
  exact_mod_cast (dvd_prod_of_mem (fun j : ℕ => j) (mem_filter.mpr ⟨hp,h⟩) :
    p ∣ hitPeriod S)

theorem blockPeriod_sub (P : ℤ[X]) (S : Finset ℕ) (N t k : ℕ) :
    (blockPeriod P S N:ℤ) ∣ P.eval ((blockPeriod P S N * t + k : ℕ):ℤ) - P.eval (k:ℤ) := by
  apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ P)
  rw [Nat.cast_add,add_sub_cancel_right,Nat.cast_mul]
  exact dvd_mul_right _ _

theorem blockPeriod_firstHit (P : ℤ[X]) (S : Finset ℕ) (N t k : ℕ) (w : ℕ → ℝ) :
    firstHit S w (P.eval ((blockPeriod P S N * t + k : ℕ):ℤ)) =
      firstHit S w (P.eval (k:ℤ)) := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hs,h⟩ := mem_filter.mp hp
  have hd : (p:ℤ) ∣ (blockPeriod P S N:ℤ) := by
    rw [blockPeriod,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (hitPeriod_dvd hs h) _
  have he := hd.trans (blockPeriod_sub P S N t k)
  exact if_congr (dvd_iff_dvd_of_dvd_sub he) rfl rfl

/-- 每个非零旧值都整除新值，商在窗口内逐素数同余于一。 -/
theorem blockPeriod_ratio (P : ℤ[X]) (S : Finset ℕ) (N t k : ℕ) (hk : k ∈ range N)
    (ha : P.eval (k:ℤ) ≠ 0) :
    ∃ z : ℤ, P.eval ((blockPeriod P S N * t + k : ℕ):ℤ) =
      P.eval (k:ℤ) * (1 + (hitPeriod S:ℤ)*z) := by
  have hd : P.eval (k:ℤ) ∣ ((∏ j ∈ range N, max 1 (P.eval (j:ℤ)).natAbs : ℕ):ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    have h := dvd_prod_of_mem (fun j : ℕ => max 1 (P.eval (j:ℤ)).natAbs) hk
    rwa [max_eq_right (Int.natAbs_pos.mpr ha)] at h
  have he : P.eval (k:ℤ) * (hitPeriod S:ℤ) ∣ (blockPeriod P S N:ℤ) := by
    rw [blockPeriod,Nat.cast_mul,mul_comm (hitPeriod S:ℤ)]
    exact mul_dvd_mul_right hd _
  obtain ⟨z,hz⟩ := he.trans (blockPeriod_sub P S N t k)
  exact ⟨z,by linear_combination hz⟩

theorem blockPeriod_factorization (P : ℤ[X]) (S : Finset ℕ) (N t k : ℕ)
    (hk : k ∈ range N) (ha : P.eval (k:ℤ) ≠ 0) {p : ℕ} (hs : p ∈ S) (hp : p.Prime) :
    (P.eval ((blockPeriod P S N * t + k : ℕ):ℤ)).natAbs.factorization p =
      (P.eval (k:ℤ)).natAbs.factorization p := by
  obtain ⟨z,hz⟩ := blockPeriod_ratio P S N t k hk ha
  have hn : ¬p ∣ (1 + (hitPeriod S:ℤ)*z).natAbs := by
    intro h
    have h' : (p:ℤ) ∣ 1 + (hitPeriod S:ℤ)*z := by
      rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    have h1 := (dvd_add_left (dvd_mul_of_dvd_left (hitPeriod_dvd hs hp) z)).mp h'
    have := Int.natAbs_dvd_natAbs.mpr h1
    simp only [Int.natAbs_natCast,Int.natAbs_one,Nat.dvd_one] at this
    exact hp.ne_one this
  have hn' : (1 + (hitPeriod S:ℤ)*z).natAbs ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  rw [hz,Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) hn',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero]

end FormalDerivativeRiemann.Dedekind
