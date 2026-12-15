import FormalDerivativeCollatz.CoupledTreeBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A finite positive certificate: witnesses may use any arrival times.
All sampled times are distinct. No negative reachability test is required. -/
def ForkCertificate (x r : ℕ) : Prop :=
  ∃ A : Finset ℕ, forkLimit r < A.card ∧ ∀ t ∈ A,
    shortcut^[t] x % 2 = 1 ∧ SmallFork (32^r) (shortcut^[t] x)

theorem ForkCertificate.collision {x r : ℕ} (h : ForkCertificate x r) :
    ∃ i j : ℕ, i < j ∧ shortcut^[i] x = shortcut^[j] x ∧
      ∃ A : Finset ℕ, j ≤ A.sup id ∧ forkLimit r < A.card ∧
        ∀ t ∈ A, shortcut^[t] x % 2 = 1 ∧ SmallFork (32^r) (shortcut^[t] x) := by
  obtain ⟨A, ha, hw⟩ := h
  have hh : ¬ Set.InjOn (fun t => shortcut^[t] x) (Set.Iio (A.sup id+1)) := by
    intro hi
    exact ha.not_ge (small_fork_count (r := r) hi (A := A) (f := id) injective_id.injOn
      (fun t ht => ⟨Nat.lt_succ_of_le (le_sup (f := id) ht), hw t ht⟩))
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨i, hi, j, hj, he, hn⟩ := hh
  change i < A.sup id+1 at hi
  change j < A.sup id+1 at hj
  rcases hn.lt_or_gt with h|h
  · exact ⟨i,j,h,he,A,by omega,ha,hw⟩
  exact ⟨j,i,h,he.symm,A,by omega,ha,hw⟩

theorem late_odd_samples {x : ℕ} (hx : 0 < x) (N : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, N ≤ f i ∧ shortcut^[f i] x % 2 = 1 := by
  choose next hn ho using late_odd_input hx
  let f : ℕ → ℕ := Nat.rec (next N) (fun _ t => next (t+1))
  have hm : StrictMono f := strictMono_nat_of_lt_succ fun i => hn (f i+1)
  refine ⟨f, hm, fun i => ⟨(hn N).trans (hm.monotone (Nat.zero_le i)), ?_⟩⟩
  cases i with
  | zero => exact ho N
  | succ i => exact ho (f i+1)

theorem repeat_fork_certificate {x : ℕ} (hx : 0 < x)
    (hi : ¬ Injective (fun t : ℕ => shortcut^[t] x)) :
    ∃ r : ℕ, ∀ j ≥ r, ForkCertificate x j := by
  obtain ⟨B,hB⟩ := shortcut_repeat_bounded hi
  obtain ⟨f,hf,ho⟩ := late_odd_samples hx 0
  refine ⟨3*B+1, fun j hj => ⟨(range (forkLimit j+1)).image f, ?_, ?_⟩⟩
  · rw [card_image_of_injective _ hf.injective, card_range]
    omega
  intro t ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  have h : 3*shortcut^[f i] x+1 ≤ j := by have := hB (f i); omega
  exact ⟨(ho i).2, _, 0, Nat.succ_pos _, h.trans_lt (Nat.lt_pow_self (by decide)), rfl⟩

theorem repeat_iff_fork_certificate {x : ℕ} (hx : 0 < x) :
    (¬ Injective (fun t : ℕ => shortcut^[t] x)) ↔ ∃ r : ℕ, ForkCertificate x r := by
  constructor
  · intro hi
    obtain ⟨r, h⟩ := repeat_fork_certificate hx hi
    exact ⟨r, h r le_rfl⟩
  · rintro ⟨_, h⟩ hi
    obtain ⟨_, _, hl, he, _⟩ := h.collision
    exact hl.ne (hi he)

theorem integerCollatz_iff_fork_certificate :
    IntegerCollatz ↔ OnlyUnitCycle ∧ ∀ x : ℕ, 0 < x → ∃ r : ℕ, ForkCertificate x r := by
  rw [integerCollatz_iff_escape_and_cycles, and_comm, no_escape_iff_no_slopeOptimal]
  apply and_congr_right
  intro _
  constructor
  · intro hn x hx
    apply (repeat_iff_fork_certificate hx).mp
    intro hi
    obtain ⟨y, _, _, _, hy⟩ := escape_has_slopeOptimal hx hi
    exact hn ⟨y, hy⟩
  · rintro hall ⟨x, hx⟩
    exact (repeat_iff_fork_certificate hx.1).mpr (hall x hx.1) hx.injective

end FormalDerivativeCollatz.Coupling
