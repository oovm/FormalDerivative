import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.FundamentalDomain


/-! Periodize on the full integer lattice, retaining the joint frequency vector. -/
namespace FormalDerivativeElementary.Torus
open MeasureTheory Topology UnitAddTorus Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {d : Type*}

noncomputable def shift (n : d → ℤ) (x : d → ℝ) : d → ℝ := fun i => n i + x i

noncomputable def project (x : d → ℝ) : UnitAddTorus d := fun i => x i

theorem project_quotient : IsQuotientMap (project (d := d)) := by
  have hs : Function.Surjective ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.mk_surjective
  have ho : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have hp : IsOpenMap (project (d := d)) :=
    IsOpenMap.piMap (f := fun _ : d => ((↑) : ℝ → UnitAddCircle))
      (fun _ => ho) (Filter.Eventually.of_forall fun _ => hs)
  refine hp.isQuotientMap (continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp (continuous_apply i)) ?_
  intro x
  choose y hy using fun i => hs (x i)
  exact ⟨y, funext hy⟩

theorem project_shift (n : d → ℤ) (x : d → ℝ) : project (shift n x) = project x := by
  ext i
  have h : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n i, by simp⟩
  exact (AddCircle.coe_add 1 _ _).trans (by rw [h, zero_add]; rfl)

theorem project_fiber {x y : d → ℝ} (h : project x = project y) :
    ∃ n : d → ℤ, x = shift n y := by
  have he (i : d) : ((x i - y i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_sub 1 _ _).trans (sub_eq_zero.mpr (congrFun h i))
  choose n hn using fun i => (AddCircle.coe_eq_zero_iff 1).mp (he i)
  exact ⟨n, funext fun i => by
    have hi : (n i : ℝ) = x i - y i := by simpa using hn i
    simp [shift, hi]⟩

/-- Descend an arbitrary continuous periodization along the product quotient. -/
theorem descend (f : (d → ℝ) → ℂ)
    (hc : Continuous fun x => ∑' n : d → ℤ, f (shift n x)) :
    ∃ F : C(UnitAddTorus d, ℂ), ∀ x, F (project x) = ∑' n : d → ℤ, f (shift n x) := by
  let s := Function.surjInv project_quotient.surjective (α := d → ℝ)
  let g := fun x : UnitAddTorus d => ∑' n : d → ℤ, f (shift n (s x))
  have hg (x : d → ℝ) : g (project x) = ∑' n : d → ℤ, f (shift n x) := by
    obtain ⟨k, hk⟩ := project_fiber (show project (s (project x)) = project x from
      Function.surjInv_eq project_quotient.surjective _)
    unfold g
    rw [hk, ← (Equiv.addRight k).tsum_eq (fun n => f (shift n x))]
    exact tsum_congr fun n => congrArg f (funext fun i => by simp [shift, add_assoc])
  refine ⟨⟨g, project_quotient.continuous_iff.mpr ?_⟩, hg⟩
  exact (show g ∘ project = _ from funext hg).symm ▸ hc

variable [Fintype d]

private theorem unfold_integral (f : (d → ℝ) → ℂ) (hc : Continuous f) (hi : Integrable f) :
    (∫ x in {x : d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)},
      ∑' n : d → ℤ, f (shift n x)) = ∫ x, f x := by
  let inst : AddAction (d → ℤ) (d → ℝ) := {
    vadd := shift
    zero_vadd := by
      intro x
      change shift 0 x = x
      funext i
      simp [shift]
    add_vadd := by
      intro m n x
      change shift (m + n) x = shift m (shift n x)
      funext i
      simp [shift, add_assoc] }
  have : MeasurableConstVAdd (d → ℤ) (d → ℝ) :=
    ⟨fun n => (measurable_const (a := fun i => (n i : ℝ))).add measurable_id⟩
  have : VAddInvariantMeasure (d → ℤ) (d → ℝ) volume :=
    ⟨fun n _ _ => measure_preimage_add (μ := volume) (fun i => (n i : ℝ)) _⟩
  have hd : IsAddFundamentalDomain (d → ℤ)
      {x : d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} volume := by
    refine IsAddFundamentalDomain.mk' (MeasurableSet.univ_pi' fun i => measurableSet_Ioc).nullMeasurableSet ?_
    intro x
    have hx (i : d) : ∃! k : ℤ, (k : ℝ) + x i ∈ Ioc (0 : ℝ) (0+1) := by
      simpa [add_comm] using existsUnique_add_zsmul_mem_Ioc (zero_lt_one : (0 : ℝ) < 1) (x i) 0
    exact ⟨fun i => (hx i).choose, fun i => (hx i).choose_spec.1, fun n hn =>
      funext fun i => (hx i).choose_spec.2 _ (hn i)⟩
  rw [hd.integral_eq_tsum'' f hi]
  apply integral_tsum (f := fun n x => f (shift n x))
  · intro n
    exact (hc.comp (show Continuous (shift n) by unfold shift; fun_prop)).aestronglyMeasurable
  · exact (hd.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm.trans_ne hi.2.ne

/-- The sampled integral is over the whole vector space. No separability
of the summand in its different coordinates is assumed. -/
noncomputable def sample (f : (d → ℝ) → ℂ) (m : d → ℤ) : ℂ :=
  ∫ x, mFourier (-m) (project x) * f x

theorem coefficient (f : (d → ℝ) → ℂ) (hc : Continuous f)
    (F : C(UnitAddTorus d, ℂ)) (hF : ∀ x, F (project x) = ∑' n : d → ℤ, f (shift n x))
    (m : d → ℤ) (hi : Integrable fun x => mFourier (-m) (project x) * f x) :
    mFourierCoeff F m = sample f m := by
  rw [sample, ← unfold_integral (fun x => mFourier (-m) (project x) * f x) (((mFourier (-m)).continuous.comp
    project_quotient.continuous).mul hc) hi, mFourierCoeff_eq_integral _ _ 0]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc) ?_
  intro x _
  change mFourier (-m) (project x) * F (project x) = _
  simp only [hF, project_shift, tsum_mul_left]

theorem poisson (f : (d → ℝ) → ℂ) (hc : Continuous f)
    (hp : Continuous fun x => ∑' n : d → ℤ, f (shift n x))
    (hi : ∀ m : d → ℤ, Integrable fun x => mFourier (-m) (project x) * f x)
    (hs : Summable (sample f)) :
    HasSum (sample f) (∑' n : d → ℤ, f (fun i => (n i : ℝ))) := by
  obtain ⟨F,hF⟩ := descend f hp
  have he : mFourierCoeff F = sample f := funext fun m => coefficient f hc F hF m (hi m)
  have h := hasSum_mFourier_series_apply_of_summable (f := F) (he.symm ▸ hs) (project 0)
  rw [he, hF] at h
  have hz (n : d → ℤ) : shift n 0 = fun i => (n i : ℝ) := by
    funext i
    simp [shift]
  simpa [mFourier, project, hz, fourier_eval_zero] using h

end FormalDerivativeElementary.Torus
