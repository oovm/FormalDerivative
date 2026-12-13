import FormalDerivativeRiemann.DedekindFrobRealPrimeSum

/-! Extract one closed section and its complete prime sums, uniformly in the dilations. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

set_option maxRecDepth 4096

noncomputable def meshLogWidth (N : ℕ) (L r : ℝ) (c : ℕ → ℝ) (f : ℕ → ℤ) : ℝ :=
  ∑ i ∈ range N, (Real.log (Real.exp (c (i+1) - r + f i * L)) -
    Real.log (Real.exp (c i + r + f i * L)))

theorem trimmedPowerBand.real_excess {ω : ℕ → ℝ} {d q n B m J : ℕ} {U : Finset ℝ} {w : ℝ}
    (h : trimmedPowerBand ω d q n B m U w) (hq : 1 < q) (hn : 0 < n)
    (hB : B = q^n) (hm : m = B^J) (hJ : 101 ≤ J) (hb : 1000*(J+1) ≤ B)
    (hu : ∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) :
    ∃ (c : ℕ → ℝ) (f : ℕ → ℤ),
      let L := Real.log q
      let ε := 1/(m:ℝ)^20
      let D := realLiftCells (m^4) L 0 c f
      let A := realLiftCells (m^4) L ε c f
      dispersedMesh (commonPrimeSample B m) (fun p : ℕ => Real.log p) (m^4) L ε c ∧
      2*ε < L/((m^4:ℕ):ℝ)/2 ∧
      D ⊆ Set.Icc (1/(B:ℝ)) B ∧
      (∀ x : ℝ, 0 < x → ∃ k : ℤ, x*(q:ℝ)^k ∈ D) ∧
      meshLogWidth (m^4) L 0 c f = L ∧
      L - 1/(m:ℝ)^3 ≤ meshLogWidth (m^4) L ε c f ∧
      (∀ x ∈ A, ∀ y : ℝ, |y-x| ≤ 1/(m:ℝ)^100 → y ∈ interior D) ∧
      ∀ s : ℝ, inLogBand U w s → ∃ V : Finset ℕ,
        (∀ p : ℕ, p ∈ V ↔ p.Prime ∧ s/((m:ℝ)^2 * (B:ℝ)^100)*p ∈ A) ∧
        L / d + (B:ℝ)/m < ∑ p ∈ V, ω p := by
  obtain ⟨c,f,hc,hf,hs⟩ := h
  obtain ⟨h32,hbm,hL,hlm,_⟩ := log_power_rounding_bounds (d := d) hq hn hB hJ hb
  have he : (m:ℝ) = (B:ℝ)^J := by rw [hm,Nat.cast_pow]
  rw [← he] at hbm hlm
  have h2 : (2:ℝ) ≤ B := by linarith
  have bp : 0 < B := by omega
  have mp : 0 < m := by rw [hm]; positivity
  obtain ⟨hd,hw⟩ := power_trim_budget h2 hbm
  have heps : 0 < 1/(m:ℝ)^20 := by positivity
  have hbuf {x y : ℝ} (hx : x ∈ realLiftCells (m^4) (Real.log q) (1/(m:ℝ)^20) c f)
      (hy : |y-x| ≤ 1/(m:ℝ)^100) := realLiftCells.buffer hc hq hB hf heps hd hx hy
  have hr := realLiftCells.range hc hq hB hf
  have ha : realLiftCells (m^4) (Real.log q) (1/(m:ℝ)^20) c f ⊆ Set.Icc (1/(B:ℝ)) B := by
    intro x hx
    exact hr (interior_subset (hbuf hx (y := x) (by rw [sub_self,abs_zero]; positivity)))
  refine ⟨c,f,hc,?_,hr,fun _ hx => realLiftCells.covers hc hq f hx,?_,?_,
    fun _ hx _ hy => hbuf hx hy,?_⟩
  · rw [Nat.cast_pow]
    exact (power_mesh_fit (h32.trans hbm) hL hlm).2.1
  · rw [meshLogWidth,hc.lift_length,mul_zero,mul_zero,sub_zero]
  · unfold meshLogWidth
    rw [hc.lift_length,Nat.cast_pow]
    exact sub_le_sub_left hw _
  · intro s hsu
    have hsb := inLogBand.bounds (Nat.cast_pos.mpr bp) hu hsu
    refine ⟨(commonPrimeSample B m).filter (fun p : ℕ =>
      s/((m:ℝ)^2*(B:ℝ)^100)*p ∈ realLiftCells (m^4) (Real.log q) (1/(m:ℝ)^20) c f),
      real_cell_all_primes (by linarith only [h2]) mp hsb ha,?_⟩
    rw [real_cell_prime_filter bp mp (zero_lt_one.trans_le hsb.1)]
    have ht := hs s hsu
    rw [lifted_prime_sum hc hq heps f ω (logPrimeScale B m) (Real.log s)] at ht
    exact ht

end FormalDerivativeRiemann.Dedekind
