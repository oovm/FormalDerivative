import FormalDerivativeRiemann.DedekindHigherPowers

/-!
# 按范数逐项拆分素理想与高次幂
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal Complex
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeNormWeight (n : ℕ) : ℂ :=
  ∑' P : {P : PrimeIdeal K // absNorm P.val = n}, Complex.log (absNorm P.val.val)

noncomputable def higherWeight (n : ℕ) : ℂ :=
  ∑' x : {x : PowerIndex K // powerNorm K x = n},
    if x.val.2 = 0 then 0 else Complex.log (absNorm x.val.1.val)

theorem normMangoldt_split (n : ℕ) :
    normMangoldt K n = primeNormWeight K n + higherWeight K n := by
  let X := {x : PowerIndex K // powerNorm K x = n}
  let e : {P : PrimeIdeal K // absNorm P.val = n} → X :=
    fun P => ⟨(P.val,0), by simpa [powerNorm] using P.property⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun x : X => x.val.1) h)
  let F (x : X) := if x.val.2 = 0 then Complex.log (absNorm x.val.1.val) else 0
  have hr : Function.support F ⊆ Set.range e := by
    rintro ⟨⟨P,k⟩,hk⟩ hx
    cases k with
    | zero => exact ⟨⟨P, by simpa [powerNorm] using hk⟩, rfl⟩
    | succ k => exact (hx (by simp [F])).elim
  have hf : primeNormWeight K n = ∑' x : X, F x := by
    rw [← hi.tsum_eq hr]
    simp [primeNormWeight, F, e]
  let _ : Finite X := powerNorm_finite K n
  let _ := Fintype.ofFinite X
  let G (x : X) := if x.val.2 = 0 then 0 else Complex.log (absNorm x.val.1.val)
  have hh : higherWeight K n = ∑' x : X, G x := rfl
  rw [hf, hh, ← Summable.tsum_add (hasSum_fintype F).summable (hasSum_fintype G).summable]
  change (∑' x : X, Complex.log (absNorm x.val.1.val)) = _
  apply tsum_congr
  intro x
  by_cases h : x.val.2 = 0 <;> simp [F, G, h]

noncomputable def maskedPower (s : ℂ) (x : PowerIndex K) : ℂ :=
  if x.2 = 0 then 0 else primePowerTerm K s x.1 x.2

theorem maskedPower_summable {s : ℂ} (hs : 1/2 < s.re) : Summable (maskedPower K s) := by
  let e (x : PowerIndex K) : PowerIndex K := (x.1,x.2+1)
  have hi : Function.Injective e := by
    rintro ⟨P,k⟩ ⟨Q,l⟩ h
    simpa [e] using h
  have hz (x : PowerIndex K) (hx : x ∉ Set.range e) : maskedPower K s x = 0 := by
    rcases x with ⟨P,_|k⟩
    · simp [maskedPower]
    · exact (hx ⟨(P,k),rfl⟩).elim
  apply (hi.summable_iff hz).mp
  refine (higherTerm_summable K hs).congr ?_
  intro x
  simp [Function.comp_apply, higherTerm, maskedPower, e]

theorem higherWeight_summable {s : ℂ} (hs : 1/2 < s.re) :
    LSeriesSummable (higherWeight K) s := by
  refine ((maskedPower_summable K hs).hasSum.tsum_fiberwise (powerNorm K)).summable.congr ?_
  intro n
  by_cases hn : n = 0
  · subst n
    have he : IsEmpty {x : PowerIndex K // powerNorm K x = 0} :=
      ⟨fun x => (zero_lt_one.trans (powerNorm_gt_one K x.val)).ne' x.property⟩
    let _ : IsEmpty ↥(powerNorm K ⁻¹' {0}) := he
    rw [LSeries.term_zero, tsum_empty]
  rw [LSeries.term_of_ne_zero hn, higherWeight, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  by_cases hx : x.val.2 = 0
  · simp [maskedPower,hx]
  rw [maskedPower, ite_eq_right hx, ite_eq_right hx, primePowerTerm, ← idealTerm_pow,
    idealTerm, show absNorm (x.val.1.val ^ (x.val.2+1)) = n from x.property,
    LSeries.term_of_ne_zero hn, ← mul_div_assoc, mul_one]

end FormalDerivativeRiemann.Dedekind
