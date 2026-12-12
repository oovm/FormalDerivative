import FormalDerivativeSzpiro.MarkedFormsBound

/-! A failure of the switch bound gives separated points over the
original field. Both the local loss and the height refer to the same point. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open Filter

noncomputable def markedHeight (z : K) : ℝ := logHeight (affine (-z))

def badPoint (δ B : ℝ) (S : Set K) (z : K) : Prop :=
  z ∉ S ∧ z ≠ 0 ∧ z ≠ 1 ∧ joint z + B < frameExcess δ z

theorem bad_above {δ : ℝ} (hδ : 0 ≤ δ) (hb : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M : ℝ) :
    ∃ z : K, badPoint δ B S z ∧ M < markedHeight z := by
  obtain ⟨t,hr,hh,hbad⟩ := escaping_sequence hδ hb
  have avoid : ∀ᶠ n in atTop, -(t n) ∉ S := by
    filter_upwards [escape_finite hh (hS.image (fun z => -z))] with n hn hm
    exact hn ⟨-t n,hm,neg_neg _⟩
  have large : ∀ᶠ n : ℕ in atTop, B + archError K < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,hout,hn,hM⟩ := (avoid.and (large.and (hh.eventually (eventually_gt_atTop M)))).exists
  obtain ⟨ht,hs⟩ := hr n
  have h1 : -t n ≠ 1 := by
    intro he
    apply hs
    rw [← he,add_neg_cancel]
  have he : logHeight (affine (t n)) = logHeight (jac (t n)) := by
    rw [scale_jac ht hs,logHeight_smul_eq_logHeight _ (mul_ne_zero ht hs)]
  refine ⟨-t n,⟨hout,neg_ne_zero.mpr ht,h1,?_⟩,?_⟩
  · have hf := (frame_loss_window ht hs).1
    rw [he] at hf
    rw [joint_eq ht hs,frameExcess,neg_neg,he]
    linarith only [hf,hn,hbad n]
  · rwa [markedHeight,neg_neg,he]

/-- A single infinite list works for every finite length. The gap is
imposed on the projective heights themselves, not on sequence indices. -/
theorem bad_sequence {δ : ℝ} (hδ : 0 ≤ δ) (hb : ¬ SwitchBound K δ)
    {S : Set K} (hS : S.Finite) (B M b : ℝ) :
    ∃ z : ℕ → K, (∀ i, badPoint δ B S (z i) ∧ M < markedHeight (z i)) ∧
      Function.Injective z ∧
      ∀ i j, i < j → b * markedHeight (z i) < markedHeight (z j) := by
  choose pick hp using fun x : ℝ => bad_above hδ hb hS B (max M (max x (b*x)))
  let z : ℕ → K := Nat.rec (pick 0) (fun _ w => pick (markedHeight w))
  have step (i : ℕ) : markedHeight (z i) < markedHeight (z (i+1)) ∧
      b * markedHeight (z i) < markedHeight (z (i+1)) := by
    exact max_lt_iff.mp (max_lt_iff.mp (hp (markedHeight (z i))).2).2
  have inc : StrictMono (fun i => markedHeight (z i)) :=
    strictMono_nat_of_lt_succ fun i => (step i).1
  have good (x : ℝ) := And.intro (hp x).1 (max_lt_iff.mp (hp x).2).1
  refine ⟨z,?_,?_,?_⟩
  · rintro (_|i)
    · exact good 0
    · exact good (markedHeight (z i))
  · intro i j he
    exact inc.injective (congrArg markedHeight he)
  · intro i j hij
    exact (step i).2.trans_le (inc.monotone (Nat.succ_le_of_lt hij))

end FormalDerivative.Szpiro.FieldProfile.Line
