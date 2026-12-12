import FormalDerivativeRiemann.DedekindConeCount

/-!
# 格点缩放差与任意阶平移差分
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {A R : Type*} [AddCommGroup A] [Fintype R]

/-- 对完整的余类代表求平移差，先保留未归一化的形式。 -/
noncomputable def residueDiff (v : R → A) (f : A → ℂ) (x : A) : ℂ :=
  ∑ r, (f x - f (v r + x))

noncomputable def scaleDefect (q m : ℕ) (f : A → ℂ) : ℂ :=
  (∑' x, f x) - (q : ℂ) * ∑' x, f (m • x)

theorem residueDiff_summable (v : R → A) {f : A → ℂ} (hf : Summable f) :
    Summable (residueDiff v f) := by
  unfold residueDiff
  exact summable_sum fun r _ => hf.sub (hf.comp_injective (add_right_injective (v r)))

theorem residueDiff_tsum (v : R → A) {f : A → ℂ} (hf : Summable f) :
    ∑' x, residueDiff v f x = 0 := by
  have h (r : R) : Summable (fun x => f (v r + x)) :=
    hf.comp_injective (add_right_injective (v r))
  unfold residueDiff
  rw [Summable.tsum_finsetSum (fun r _ => hf.sub (h r))]
  apply sum_eq_zero
  intro r _
  rw [hf.tsum_sub (h r), sub_eq_zero]
  exact ((Equiv.addLeft (v r)).tsum_eq f).symm

theorem scaled_residueDiff_tsum {m : ℕ} {v : R → A}
    (e : R × A ≃ A) (he : ∀ r x, e (r,x) = v r + m • x)
    (hm : Function.Injective (fun x : A => m • x))
    {f : A → ℂ} (hf : Summable f) :
    (∑' x, residueDiff v f (m • x)) = -scaleDefect (Fintype.card R) m f := by
  have h (r : R) : Summable (fun x => f (v r + m • x)) :=
    hf.comp_injective ((add_right_injective (v r)).comp hm)
  have hs : (∑ r, ∑' x, f (v r + m • x)) = ∑' x, f x := by
    have ht := (hf.comp_injective e.injective).tsum_prod
    refine Eq.trans ?_ (e.tsum_eq f)
    simpa only [Function.comp_apply, tsum_fintype, he] using ht.symm
  have hg : Summable (fun x : A => f (m • x)) := hf.comp_injective hm
  unfold residueDiff scaleDefect
  rw [Summable.tsum_finsetSum (fun r _ => hg.sub (h r))]
  simp_rw [hg.tsum_sub (h _)]
  rw [sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, neg_sub]

theorem scaleDefect_residueDiff {m : ℕ} {v : R → A}
    (e : R × A ≃ A) (he : ∀ r x, e (r,x) = v r + m • x)
    (hm : Function.Injective (fun x : A => m • x))
    {f : A → ℂ} (hf : Summable f) :
    scaleDefect (Fintype.card R) m (residueDiff v f) =
      (Fintype.card R : ℂ) * scaleDefect (Fintype.card R) m f := by
  rw [scaleDefect, residueDiff_tsum v hf, scaled_residueDiff_tsum e he hm hf]
  ring

theorem scaleDefect_iterate {m : ℕ} {v : R → A}
    (e : R × A ≃ A) (he : ∀ r x, e (r,x) = v r + m • x)
    (hm : Function.Injective (fun x : A => m • x))
    {f : A → ℂ} (hf : Summable f) (k : ℕ) :
    Summable ((residueDiff v)^[k] f) ∧
    scaleDefect (Fintype.card R) m ((residueDiff v)^[k] f) =
      (Fintype.card R : ℂ)^k * scaleDefect (Fintype.card R) m f := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨residueDiff_summable v ih.1, ?_⟩
    rw [scaleDefect_residueDiff e he hm ih.1, ih.2, pow_succ']
    ring

end FormalDerivativeRiemann.Dedekind
