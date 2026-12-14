import FormalDerivativeCollatz.WindowTransfer

/-! The odd part of an invariant set carries a fixed share of its mass.
Group the even levels until the two disjoint odd lifts fit below N. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P : ℕ → Prop}

theorem odd_mass_mono {M N : ℕ} (hle : M ≤ N) :
    (oddWindows P 0 M).card ≤ (oddWindows P 0 N).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hm,ho⟩ := mem_filter.mp hn
  obtain ⟨hp,hq,hr⟩ := mem_single_window.mp hm
  exact mem_filter.mpr ⟨mem_single_window.mpr ⟨hp,hq.trans hle,hr⟩,ho⟩

theorem halve_even_mass (hP : OrbitInvariant P) (N : ℕ) :
    (windows P 0 N).card ≤ (oddWindows P 0 N).card + (windows P 0 (N/2)).card := by
  have hsub : windows P 0 N ⊆ oddWindows P 0 N ∪
      (windows P 0 (N/2)).image (fun n => 2*n) := by
    intro n hn
    by_cases ho : Odd n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,ho⟩)
    have he : n%2 = 0 := by rw [Nat.odd_iff] at ho; omega
    obtain ⟨a,b,c⟩ := mem_single_window.mp hn
    have hp : P (n/2) := by simpa [ordinary,he] using (hP n).mpr c
    exact mem_union_right _ (mem_image.mpr
      ⟨n/2,mem_single_window.mpr ⟨by omega,by omega,hp⟩,by omega⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem dyadic_mass_split (hP : OrbitInvariant P) (k N : ℕ) :
    (windows P 0 N).card ≤ k * (oddWindows P 0 N).card + (windows P 0 (N/2^k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := halve_even_mass hP (N/2^k)
    have ho := odd_mass_mono (P := P) (Nat.div_le_self N (2^k))
    rw [Nat.div_div_eq_div_mul,← pow_succ] at h
    rw [Nat.succ_mul]
    omega

theorem invariant_odd_mass :
    ∃ k : ℕ, 0 < k ∧ ∀ (P : ℕ → Prop), OrbitInvariant P → ∀ N,
      (windows P 0 N).card ≤ 2*k * (oddWindows P 0 N).card := by
  obtain ⟨K,hK,h⟩ := odd_window_transfer 0
  refine ⟨K,by omega,fun P hP N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hz : N = 0
    · subst N
      simp [windows]
    have hk : K < 2^K := Nat.lt_pow_self (by decide : 1 < 2)
    have ht := ih (N/2^K) (Nat.div_lt_self (by omega) (by omega))
    have hsize : K*(N/2^K) ≤ N :=
      (Nat.mul_le_mul_right _ hk.le).trans (Nat.mul_div_le N (2^K))
    have hodd := (h P hP _).trans (odd_mass_mono hsize)
    have hd := Nat.mul_le_mul_left K hodd
    rw [← mul_assoc,mul_comm K 2] at hd
    have hsplit := dyadic_mass_split hP K N
    rw [mul_assoc]
    omega

theorem invariant_window_transfer (m : ℕ) :
    ∃ K L : ℕ, 1 < K ∧ 0 < L ∧ ∀ (P : ℕ → Prop), OrbitInvariant P → ∀ N,
      (windows P 0 N).card ≤ L * (oddWindows P m (K*N)).card := by
  obtain ⟨k,hk,h⟩ := invariant_odd_mass
  obtain ⟨K,hK,ht⟩ := odd_window_transfer m
  refine ⟨K,k,hK,hk,fun P hP N => ?_⟩
  apply (h P hP N).trans
  rw [mul_comm 2 k,mul_assoc]
  exact Nat.mul_le_mul_left _ (ht P hP N)

end FormalDerivativeCollatz
