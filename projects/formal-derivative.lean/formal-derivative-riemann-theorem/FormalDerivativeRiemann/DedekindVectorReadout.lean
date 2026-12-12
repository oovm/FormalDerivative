import FormalDerivativeRiemann.DedekindTableDivisors

/-!
# 用唯一的整数代表交换素数求和与乘法表向量求和
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K ι : Type*} [Field K] [Fintype ι] (b : Basis ι ℤ (𝓞 K))

def CanonicalSolution (m : ℕ) (v : ι → ℤ) : Prop :=
  (∀ i, 0 ≤ v i ∧ v i < m) ∧ TableSolution b m (fun i => (v i : ZMod m))

noncomputable def canonicalBox (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ : ι => Icc (0 : ℤ) (n : ℤ))

theorem canonical_in_box {m n : ℕ} (hm : m ≤ n) {v : ι → ℤ} (hv : CanonicalSolution b m v) :
    v ∈ canonicalBox ι n := by
  exact Fintype.mem_piFinset.mpr fun i =>
    mem_Icc.mpr ⟨(hv.1 i).1, (hv.1 i).2.le.trans (Int.ofNat_le.mpr hm)⟩

noncomputable def canonicalTableEquiv (m : ℕ) [NeZero m] :
    {v : ι → ℤ // CanonicalSolution b m v} ≃
      {w : ι → ZMod m // TableSolution b m w} where
  toFun v := ⟨fun i => (v.val i : ZMod m),v.property.2⟩
  invFun w := ⟨fun i => ((w.val i).val : ℤ), by
    refine ⟨fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (w.val i).val_lt⟩, ?_⟩
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using w.property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    change (((v.val i : ZMod m).val : ℕ) : ℤ) = v.val i
    rw [ZMod.val_intCast,
      Int.emod_eq_of_lt (v.property.1 i).1 (v.property.1 i).2]
  right_inv w := by
    apply Subtype.ext
    funext i
    change (((w.val i).val : ℤ) : ZMod m) = w.val i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem canonical_count {m n : ℕ} [NeZero m] (hm : m ≤ n) :
    ((canonicalBox ι n).filter (CanonicalSolution b m)).card = reductionCount K m := by
  let S := (canonicalBox ι n).filter (CanonicalSolution b m)
  let e : ↥S ≃ {v : ι → ℤ // CanonicalSolution b m v} :=
    Equiv.subtypeEquivRight fun v => by
      simp only [S, mem_filter]
      exact ⟨And.right, fun h => ⟨canonical_in_box b hm h,h⟩⟩
  rw [reductionCount_table b, ← Nat.card_congr (canonicalTableEquiv b m),
    ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

noncomputable def vectorPrimes (n : ℕ) (v : ι → ℤ) : Finset ℕ :=
  (Nat.primesLE n).filter fun p => CanonicalSolution b p v

noncomputable def vectorReadout (n : ℕ) : ℂ :=
  ∑ v ∈ canonicalBox ι n, ∑ p ∈ vectorPrimes b n v, Complex.log p

theorem vectorReadout_eq (n : ℕ) :
    vectorReadout b n = ∑ p ∈ Nat.primesLE n, (reductionCount K p : ℂ) * Complex.log p := by
  unfold vectorReadout vectorPrimes
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hp
  let _ : NeZero p := ⟨hpr.ne_zero⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, canonical_count b hpn]

theorem vectorReadout_exceeds [NumberField K] {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlt : ρ.re < 1) {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖vectorReadout b n - (n : ℂ)‖ := by
  simp_rw [vectorReadout_eq]
  exact reductionError_exceeds K hz hlt ha hρ C N

end FormalDerivativeRiemann.Dedekind
