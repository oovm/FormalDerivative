import FormalDerivativeRiemann.DedekindUnfoldCone

/-!
# 沿单位轨道平滑分配每个理想的权重

先对非负的范数求和取得绝对可和性，再交换复数级数。锥外的格点也参加求和。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Ideal
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K)

theorem LogWeight.distribute {ι : Type*} (y : ι → logSpace K) {f : ι → ℂ} {v : ℂ}
    (hf : HasSum f v) :
    HasSum (fun p : ι × unitLattice K => (W.val (p.2.val + y p.1) : ℂ) * f p.1) v := by
  let F (p : ι × unitLattice K) := (W.val (p.2.val + y p.1) : ℂ) * f p.1
  have hn (i : ι) : HasSum (fun l : unitLattice K => ‖F (i, l)‖) ‖f i‖ := by
    simpa only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W.nonneg _),
      one_mul] using (W.partition (y i)).mul_right ‖f i‖
  have hs : Summable F := by
    rw [← summable_norm_iff]
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (hn i).summable, ?_⟩
    exact hf.summable.norm.congr fun i => (hn i).tsum_eq.symm
  have h (i : ι) : HasSum (fun l : unitLattice K => F (i, l)) (f i) := by
    have hc : HasSum (fun l : unitLattice K => (W.val (l.val + y i) : ℂ)) ((1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum (W.partition (y i))
    simpa only [F, Complex.ofReal_one, one_mul] using hc.mul_right (f i)
  rw [hs.hasSum_iff, hs.tsum_prod]
  exact (tsum_congr fun i => (h i).tsum_eq).trans hf.tsum_eq

noncomputable def smoothLatticeTerm (J : (Ideal (𝓞 K))⁰) (w : ℝ → ℂ)
    (x : ArchLattice K J) : ℂ :=
  if mixedEmbedding.norm x.val = 0 then 0 else
    (W.val (logMap x.val) : ℂ) * w (mixedEmbedding.norm x.val / absNorm J.val)

variable {J : (Ideal (𝓞 K))⁰}

theorem smoothLatticeTerm_unfold (w : ℝ → ℂ) (a : idealSet K J) (l : unitLattice K) :
    smoothLatticeTerm W J w (unfoldCone (a, l)) =
      (W.val (l.val + logMap a.val) : ℂ) * w (coneHeight K J a) := by
  rw [smoothLatticeTerm, unfoldCone_norm, ite_eq_right (norm_pos_of_mem a.property.1).ne',
    unfoldCone_log, coneHeight]

theorem smoothLatticeTerm_hasSum {w : ℝ → ℂ} {v : ℂ}
    (hw : HasSum (fun a : idealSet K J => w (coneHeight K J a)) v) :
    HasSum (smoothLatticeTerm W J w) v := by
  have hz (x : ArchLattice K J) (hx : x ∉ Set.range (unfoldCone (J := J))) :
      smoothLatticeTerm W J w x = 0 := by
    have he : mixedEmbedding.norm x.val = 0 := by
      by_contra hn
      exact hx (mem_range_unfoldCone x hn)
    rw [smoothLatticeTerm, ite_eq_left he]
  apply ((unfoldCone_injective J).hasSum_iff hz).mp
  refine (W.distribute (fun a : idealSet K J => logMap a.val) hw).congr_fun ?_
  rintro ⟨a, l⟩
  exact smoothLatticeTerm_unfold W w a l

theorem smoothClass_weight_hasSum {C : ClassGroup (𝓞 K)} (hJ : ClassGroup.mk0 J = C⁻¹)
    (w : ℝ → ℂ) {v : ℂ} (hw : HasSum (fun I : ClassIdeals K C => w (absNorm I.val.val)) v) :
    HasSum (smoothLatticeTerm W J w) ((torsionOrder K : ℂ) * v) :=
  smoothLatticeTerm_hasSum W (w := w) (cone_weight_hasSum hJ w hw)

end FormalDerivativeRiemann.Dedekind
