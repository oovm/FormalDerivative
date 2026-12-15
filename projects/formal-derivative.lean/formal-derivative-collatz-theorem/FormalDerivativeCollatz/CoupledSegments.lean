import FormalDerivativeCollatz.CoupledUpper
import FormalDerivativeCollatz.CoupledHits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

theorem chain_step {k m n : ℕ} (h : Synced k m n) (ha : Synced k 1 (n+m)) :
    Synced k (m+1) n := by
  intro i hi
  by_cases hh : i ≤ m
  · exact h i hh
  rw [show i = m+1 by omega,← add_assoc]
  exact ⟨(h m le_rfl).1.trans (ha 1 le_rfl).1,(h m le_rfl).2.trans (ha 1 le_rfl).2⟩

theorem chain_misses (k m a N : ℕ) :
    misses (Synced k (m+1)) a N ≤ misses (Synced k m) a N + misses (Synced k 1) (a+m) N := by
  simp only [misses_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : Synced k m (a+t) → Synced k 1 (a+m+t) → Synced k (m+1) (a+t) := by
    rw [show a+m+t = a+t+m by omega]
    exact chain_step
  split_ifs <;> first | norm_num; done | tauto

theorem chain_period (k m a : ℕ) :
    misses (Synced k m) a (2^k) ≤ (m:ℝ) * (2:ℝ)^k * survival k (0,1) := by
  induction m with
  | zero =>
    have h (n : ℕ) : Synced k 0 n := by
      intro i hi
      simp [Nat.eq_zero_of_le_zero hi]
    simp [misses_sum,h]
  | succ m ih =>
    refine (chain_misses k m a _).trans ?_
    rw [adjacent_exact,Nat.cast_succ]
    linarith only [ih]

theorem chain_interval (k m a N : ℕ) :
    misses (Synced k m) a N ≤ (m:ℝ) * (N + (2:ℝ)^k) * survival k (0,1) := by
  have hb (q : ℕ) :
      misses (Synced k m) a (2^k*q) ≤ (m:ℝ) * ((2:ℝ)^k*q) * survival k (0,1) := by
    induction q with
    | zero => simp [misses]
    | succ q ih =>
      rw [Nat.mul_succ,misses_add,Nat.cast_succ]
      linarith only [ih,chain_period k m (a+2^k*q)]
  let q := N / 2^k + 1
  have hl : N ≤ 2^k*q := by
    unfold q
    rw [Nat.mul_succ]
    have := Nat.mod_lt N (Nat.two_pow_pos k)
    have := Nat.div_add_mod N (2^k)
    omega
  have hh : (2:ℝ)^k*q ≤ N + (2:ℝ)^k := by
    exact_mod_cast (show 2^k*q ≤ N+2^k by
      unfold q
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have h := hb q
  rw [hr,misses_add] at h
  have hm : 0 ≤ misses (Synced k m) (a+N) r := Nat.cast_nonneg _
  exact ((le_add_of_nonneg_right hm).trans h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (survival_bounds _ _).1)

theorem growing_segments : ∃ C : ℝ, 0 < C ∧ ∀ k m a N : ℕ,
    Real.sqrt k * misses (Synced k m) a N ≤ C * m * (N + (2:ℝ)^k) := by
  obtain ⟨U,hu⟩ := reserve_exists
  have hu0 : 0 ≤ U (0,1) := (Nat.cast_nonneg _).trans (hu.lower _)
  refine ⟨136 * U (0,1) + 1,by positivity,fun k m a N => ?_⟩
  refine (mul_le_mul_of_nonneg_left (chain_interval k m a N) (Real.sqrt_nonneg _)).trans ?_
  have h : Real.sqrt k * survival k (0,1) ≤ 136 * U (0,1)+1 :=
    (survival_upper hu k _).trans (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (m:ℝ)*(N + (2:ℝ)^k))]

theorem invariant_segments (P : ℕ → Prop) (hp : ∀ n, P (ordinary n) ↔ P n)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ,
      misses (fun n => ∀ i ≤ m, P n ↔ P (n+i)) a N < ε*N := by
  have hit (d n : ℕ) : P (ordinary^[d] n) ↔ P n := by
    induction d with
    | zero => rfl
    | succ d ih => rw [iterate_succ_apply',hp,ih]
  apply uniform_of_sync m _ _ hε
  intro k
  refine ⟨0,fun n _ hs i hi => ?_⟩
  rw [← hit (k+oddSteps k n) n,← hit (k+oddSteps k n) (n+i),((sync_clock hs).2 i hi).1]

end

end FormalDerivativeCollatz.Coupling
