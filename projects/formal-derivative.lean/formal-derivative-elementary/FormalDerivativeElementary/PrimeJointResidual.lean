import FormalDerivativeElementary.JointResidual
import FormalDerivativeElementary.SharedPrimeBudget

/-! Simultaneous prime corrections on the actual finite union of supports.
The signed term is split entropy, while the cost combines rows before
taking absolute values. No coprimality is required. -/
namespace FormalDerivativeElementary.PrimeDefect

open Finset
set_option autoImplicit false

variable {I : Type*} [Fintype I]

def jointSupport (a b : I → ℕ) : Finset ℕ :=
  univ.biUnion fun i => support (a i) (b i)

private theorem joint_sum (a b : I → ℕ) (i : I) (u : ℕ → ℝ) :
    ∑ p : ↥(jointSupport a b), u p * localDefect (a i) (b i) p =
      ∑ p ∈ support (a i) (b i), u p * localDefect (a i) (b i) p := by
  refine (Finset.sum_attach (jointSupport a b)
    (fun p => u p * localDefect (a i) (b i) p)).trans ?_
  symm
  apply sum_subset (subset_biUnion_of_mem (fun j => support (a j) (b j)) (mem_univ i))
  intro p _ hp
  simp only [support, mem_union, not_or] at hp
  simp [localDefect, energy, Finsupp.notMem_support_iff.mp hp.1.1,
    Finsupp.notMem_support_iff.mp hp.1.2, Finsupp.notMem_support_iff.mp hp.2]

/-- Arbitrary positive inputs, with one relative correction per prime and
a possibly different absolute tolerance for each relation. -/
theorem joint_entropy_iff (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (r : ℕ → ℝ) (e : I → ℝ) (hr : ∀ p, 0 ≤ r p) (he : ∀ i, 0 ≤ e i) :
    (∃ t : ℕ → ℝ, (∀ p, |t p| ≤ r p) ∧ ∀ i, |corrected t (a i) (b i)| ≤ e i) ↔
    ∀ w : I → ℝ, |∑ i, w i * (((a i : ℝ) + b i) * splitEntropy (a i) (b i))| ≤
      (∑ p ∈ jointSupport a b, r p * |∑ i, w i * localDefect (a i) (b i) p|) +
        ∑ i, e i * |w i| := by
  classical
  let S := jointSupport a b
  let D : I → ↥S → ℝ := fun i p => -localDefect (a i) (b i) p
  let B : I → ℝ := fun i => ((a i : ℝ) + b i) * splitEntropy (a i) (b i)
  have hid (t : ℕ → ℝ) (i : I) :
      B i - ∑ p : ↥S, D i p * t p = corrected t (a i) (b i) := by
    unfold B D corrected
    rw [← signed_sum (ha i) (hb i), ← joint_sum a b i (fun p => 1 + t p)]
    simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add, add_mul, one_mul, sum_add_distrib]
    have hz := joint_sum a b i (fun _ => 1)
    simp only [one_mul] at hz
    rw [hz, joint_sum a b i t]
    congr 1
    exact (sum_congr rfl fun p _ => mul_comm _ _).trans (joint_sum a b i t)
  have crit := JointBalance.simultaneous_iff D B (fun p => r p) e (fun p => hr p) he
  refine Iff.trans ?_ (crit.trans ?_)
  · constructor
    · rintro ⟨t,ht,ht'⟩
      exact ⟨fun p => t p, fun p => ht p, fun i => by rw [hid]; exact ht' i⟩
    · rintro ⟨u,hu,hu'⟩
      let t : ℕ → ℝ := fun p => if h : p ∈ S then u ⟨p,h⟩ else 0
      refine ⟨t, fun p => ?_, fun i => ?_⟩
      · unfold t
        split
        · exact hu _
        · simpa using hr p
      · rw [← hid]
        have ht (p : ↥S) : t p = u p := by simp [t, p.property]
        simp_rw [ht]
        exact hu' i
  · refine forall_congr' fun w => ?_
    simp only [D, B, mul_neg, sum_neg_distrib, abs_neg]
    have hsum : (∑ p : ↥S, r p * |∑ i, w i * localDefect (a i) (b i) p|) =
        ∑ p ∈ jointSupport a b, r p * |∑ i, w i * localDefect (a i) (b i) p| :=
      Finset.sum_attach S (fun p => r p * |∑ i, w i * localDefect (a i) (b i) p|)
    rw [hsum]

end FormalDerivativeElementary.PrimeDefect
