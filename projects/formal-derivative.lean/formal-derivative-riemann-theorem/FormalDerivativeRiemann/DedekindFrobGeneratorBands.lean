import FormalDerivativeRiemann.DedekindFrobGeneratorSelection
import FormalDerivativeRiemann.DedekindFrobPowerRecurrence

/-! Keep the same subgroup throughout a family of separated intervals
and turn the reflected family directly into a smooth prime band. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K]

def generatorIntervalFamily (P : ℚ[X]) (g : P.Gal) (v : ℝ≥0)
    (T κ r b β w C : ℝ) : Prop :=
  ∃ S : Finset ℝ, T ≤ Fintype.card P.Gal * (S.card:ℝ) ∧ (S.card:ℝ) ≤ C*T ∧
    spacedStarts S w ∧ ∀ x ∈ S, T-κ*T ≤ x ∧ x+w ≤ T ∧
      ∀ Y ∈ Set.Icc x (x+w), ∀ R ∈ Set.Icc (r*T) (T/4),
        Real.exp (-β*T) < generatorWindowExcess P g v b Y R

theorem generatorIntervalFamily_of_run (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {z : ℂ} {r b κ β : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) (1/4)) (hb : 0 < b)
    (hκ : κ ∈ Set.Ioc (0:ℝ) (1/2)) (hx : z.re ≤ 0) (hβ : -z.re < β)
    (hβ' : β < 1/2) (h : positiveChannelRun K z r b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ w C : ℝ, 0 < w ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ v : ℝ≥0, (v:ℝ) = c*T → ∃ g : (minpoly ℚ (θ:K)).Gal,
      generatorIntervalFamily (minpoly ℚ (θ:K)) g v T κ r b β w C := by
  let P := minpoly ℚ (θ:K)
  let D := (Module.finrank ℚ K : ℝ) * Fintype.card P.Gal
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨c₁,hc₁,h₁⟩ := channel_positive_blocks hr.2 hκ.2 hx hβ hβ' hD h
  obtain ⟨c₂,hc₂,h₂⟩ := generatorWindow_marked_selection θ he hd hr.1 hr.2 hb.le
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro c hc hcc
  obtain ⟨L,η,hL,hη,hblocks⟩ := h₁ c hc (le_min_iff.mp hcc).1
  obtain ⟨B,hB,hmarks⟩ := h₂ c hc (le_min_iff.mp hcc).2
  obtain ⟨w,C,hw,hC,hgrid⟩ := spaced_grid_budget hκ.1 hL hη hB
  refine ⟨w,C,hw,hC,?_⟩
  filter_upwards [hblocks,hmarks,hgrid,eventually_ge_atTop 0] with T ht hm hg hT
  intro v hv
  obtain ⟨M,hM,hsel⟩ := hm v _ hv (Real.exp_pos (-β*T)).le
  let Q := fun Y => ∃ m : Bool, D * (Real.exp (-β*T) + 4 * Real.exp (-T)) <
    channelExcess K m v b Y (r*T)
  obtain ⟨U,hu,hU,hs,hclear⟩ := hg (T-κ*T) M Q hM (fun y hy hy' =>
    ht v hv y hy (by linarith only [hy']))
  let good := fun (g : P.Gal) (x : ℝ) => T-κ*T ≤ x ∧ x+w ≤ T ∧
    ∀ Y ∈ Set.Icc x (x+w), ∀ R ∈ Set.Icc (r*T) (T/4),
      Real.exp (-β*T) < generatorWindowExcess P g v b Y R
  have hall : ∀ x ∈ U, ∃ g : P.Gal, good g x := by
    intro x hx'
    obtain ⟨hl,hu',⟨m,hq⟩,hm'⟩ := hclear x hx'
    have ha : T/2 ≤ x := by linarith only [hl,mul_le_mul_of_nonneg_right hκ.2 hT]
    have htop : x+w ≤ T := by linarith only [hu']
    obtain ⟨g,hg'⟩ := hsel x (x+w) ha (le_add_of_nonneg_right hw.le)
      (by linarith only [htop,hT]) hm' m hq
    exact ⟨g,hl,htop,hg'⟩
  obtain ⟨g,S,hS,hsize,hgood⟩ := common_interval_witness U good hall
  refine ⟨g,S,hu.trans ?_,(Nat.cast_le.mpr (card_le_card hS)).trans hU,hs.subset hS,hgood⟩
  exact_mod_cast hsize

theorem generatorSmooth_of_family {P : ℚ[X]} {g : P.Gal} {q B J : ℕ} {v : ℝ≥0}
    {w C β : ℝ} (hB : 2 ≤ B) (hJ : 1 ≤ J) (hC : 0 < C)
    (hβ : β * (2*(J:ℝ) + 100) ≤ (J:ℝ) - 2)
    (hq : 1 < q) (hv : 1 ≤ (v:ℝ))
    (hf : generatorIntervalFamily P g v (logPrimeScale B (B^J))
      (1 / (2*(J:ℝ)+100)) (1 / (2*(J:ℝ)+100) / 2) (Real.log q) β w C) :
    ∃ U : Finset ℝ, Real.log (B^J : ℕ) ≤ Fintype.card P.Gal * (U.card:ℝ) ∧
      (U.card:ℝ) ≤ C*102 * Real.log (B^J : ℕ) ∧ spacedStarts U w ∧
      (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
      smoothPrimeBand (generatorLogWeight g) (Fintype.card P.Gal) q B (B^J) U w := by
  let T := logPrimeScale B (B^J)
  have hb : 0 < B := by omega
  have hl : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb)
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hT : T = (2*(J:ℝ)+100) * Real.log B := by
    simpa [T,logPrimeScale] using log_padded_power hb J 100
  have hm : Real.log (B^J : ℕ) = (J:ℝ) * Real.log B := by
    rw [Nat.cast_pow,Real.log_pow]
  have he : 1 / (2*(J:ℝ)+100) * T = Real.log B := by
    rw [hT,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  have hjl := mul_le_mul_of_nonneg_right hj hl
  have hR : Real.log B / 2 ∈ Set.Icc (1 / (2*(J:ℝ)+100) / 2 * T) (T/4) := by
    constructor
    · linarith only [he]
    · linarith only [hT,hjl,hl]
  obtain ⟨S,hlow,hup,hs,hgood⟩ := hf
  obtain ⟨U,hu,hs',hbounds,hcover⟩ := reflect_log_band (T := T) (L := Real.log B) S hs
    (fun x hx => ⟨by rw [← he]; exact (hgood x hx).1,(hgood x hx).2.1⟩)
  refine ⟨U,?_,?_,hs',hbounds,?_⟩
  · rw [hu]
    exact le_trans (show Real.log (B^J : ℕ) ≤ T by linarith only [hm,hT,hjl,hl]) hlow
  · rw [hu,mul_assoc]
    exact hup.trans (mul_le_mul_of_nonneg_left (show T ≤ 102 * Real.log (B^J : ℕ) by
      linarith only [hT,hm,hjl,hl]) hC.le)
  · have hq' := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq.le)
    refine ⟨normalWindow v (Real.log q),normalWindow_nonneg v hq',
      normalWindow_move hv _,normalWindow_period v hq',?_⟩
    intro s hs''
    obtain ⟨x,hx,hy⟩ := hcover s hs''
    have hβ' : β * (2*(J:ℝ) + (100:ℕ)) ≤ (J:ℝ) - 2 := by simpa using hβ
    have hgap := (exp_padded_margin hβ' hB).2.trans_lt ((hgood x hx).2.2 _ hy _ hR)
    have ha : 2 * ((B:ℝ) / (B^J : ℕ)) ≤ (B:ℝ)^2 / (B^J : ℕ) := by
      rw [← mul_div_assoc,sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)) (by positivity)
    simp only [generatorWindowExcess,T,sub_sub_eq_add_sub] at hgap
    simp only [sub_add_eq_add_sub]
    linarith only [hgap,ha]

end FormalDerivativeRiemann.Dedekind
