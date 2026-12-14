import FormalDerivativeCollatz.OddSection
import FormalDerivativeCollatz.OrdinaryResidue

/-! A finite test on a possible minimum, followed by the first visit to
a given section. Every tail has such a witness. Each witness contributes
at most one point, even when the travel time is unbounded. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def FloorCandidate (m : ℕ) : Prop :=
  Odd m ∧ ∀ k ≤ 5*m, m ≤ shortcut^[k] m

def FirstOddVisit (P : ℕ → Prop) (m n : ℕ) : Prop :=
  ∃ x a : ℕ → ℕ, x 0 = m ∧ (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
    ∃ j, x j = n ∧ P (x j) ∧ ∀ i < j, ¬ P (x i)

def ThinSection (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ m ≤ n, FloorCandidate m ∧ FirstOddVisit P m n

variable {P : ℕ → Prop} {m n u : ℕ}

theorem FirstOddVisit.unique (h : FirstOddVisit P m n) (h' : FirstOddVisit P m u) :
    n = u := by
  obtain ⟨x,a,hx,he,ho,j,rfl,hp,hj⟩ := h
  obtain ⟨y,b,hy,hf,ho',k,rfl,hp',hk⟩ := h'
  have ht (i : ℕ) : x i = y i := by
    induction i with
    | zero => exact hx.trans hy.symm
    | succ i ih =>
      exact odd_successor_unique (b := a i) (d := b i) (ho _) (ho' _) (by rw [he,hf,ih])
  rcases lt_trichotomy j k with hl|rfl|hg
  · exact (hk j hl ((ht j) ▸ hp)).elim
  · exact ht _
  · exact (hj k hg ((ht k).symm ▸ hp')).elim

theorem ThinSection.subset (h : ThinSection P n) : P n := by
  obtain ⟨_,_,_,_,_,_,_,_,j,rfl,hp,_⟩ := h
  exact hp

theorem OddSection.thin (hp : OddSection P) : OddSection (ThinSection P) := by
  classical
  intro x a he ho
  obtain ⟨t,_,_,_,hf⟩ := odd_tail_minimum he ho (m := 1) (by decide)
  have hc : FloorCandidate (x t) := by
    refine ⟨ho _,fun k _ => ?_⟩
    rw [← (shortcut_ordinary_counts (x t) k).1]
    exact hf _
  have hh := hp.hit_after he ho t
  let j := Nat.find hh
  have hs : ∀ i, 2^a (t+i)*x (t+(i+1)) = 3*x (t+i)+1 :=
    fun i => by rw [← add_assoc]; exact he _
  obtain ⟨k,hk⟩ := ordinary_reaches_odd (x := fun v => x (t+v))
    (a := fun v => a (t+v)) hs (fun _ => ho _) j
  refine ⟨t+j,x t,by rw [← hk]; exact hf _,hc,fun v => x (t+v),fun v => a (t+v),
    rfl,hs,fun _ => ho _,j,rfl,Nat.find_spec hh,fun i hi => Nat.find_min hh hi⟩

noncomputable def floorCandidates (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter FloorCandidate

noncomputable def sectionSample (P : ℕ → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (ThinSection P)

theorem floor_candidate_card (r : ℕ) :
    (floorCandidates (32^r)).card ≤ 2*27^r+31^r := by
  classical
  let S := floorCandidates (32^r)
  let U := S.filter fun n => 3*r ≤ oddSteps (5*r) n
  have hs : S ⊆ range (32^r) := filter_subset _ _
  have hu : U.card ≤ 31^r := many_odd_card U r ((filter_subset _ _).trans hs)
    (fun _ hn => (mem_filter.mp hn).2)
  have hsub : S ⊆ range (2*27^r) ∪ U := by
    intro n hn
    rcases lt_or_ge n (2*27^r) with hl|hl
    · exact mem_union_left _ (mem_range.mpr hl)
    refine mem_union_right _ (mem_filter.mpr ⟨hn,?_⟩)
    have hc : FloorCandidate n := (mem_filter.mp
      (show n ∈ (range (32^r)).filter FloorCandidate from hn)).2
    have hr : r < 27^r := Nat.lt_pow_self (by decide)
    have hf := hc.2 (5*r) (by omega)
    exact le_of_not_gt fun ht =>
      (shortcut_small_of_few_odd (mem_range.mp (hs hn)) ht.le).not_ge (hl.trans hf)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  exact Nat.add_le_add_left hu _

theorem thin_section_card (P : ℕ → Prop) (r : ℕ) :
    (sectionSample P (32^r)).card ≤ 2*27^r+31^r := by
  classical
  have hw (n : ℕ) (hn : n ∈ sectionSample P (32^r)) :
      ∃ m ∈ floorCandidates (32^r), FirstOddVisit P m n := by
    obtain ⟨hn',m,hml,hcm,hf⟩ := mem_filter.mp
      (show n ∈ (range (32^r)).filter (ThinSection P) from hn)
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (hml.trans_lt (mem_range.mp hn')),hcm⟩,hf⟩
  choose! f hf hg using hw
  refine le_trans ?_ (floor_candidate_card r)
  exact card_le_card_of_injOn f (fun _ hn => hf _ hn)
    (fun n hn u hu he => (hg n hn).unique (by rw [he]; exact hg u hu))

end FormalDerivativeCollatz
