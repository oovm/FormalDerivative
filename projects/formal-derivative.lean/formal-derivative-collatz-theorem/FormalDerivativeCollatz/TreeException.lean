import FormalDerivativeCollatz.TreeHeight

/-! One escaping orbit forces many distinct power exceptions inside the
original dyadic section. Their forward paths share a single target. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def TreeException (q r y n : ℕ) : Prop :=
  DyadicSection n ∧ treeFloor q r ≤ n ∧ n < 2*9^q ∧
    (∀ k, treeFloor q r ≤ ordinary^[k] n) ∧ PowerMiss (4/5) n ∧
    ∃ s, PreimageInterval y r s n

variable {x a : ℕ → ℕ} {q r y s n : ℕ}

theorem PreimageInterval.full_floor (h : PreimageInterval y r s n)
    {H : ℕ} (hf : ∀ k, H ≤ ordinary^[k] y) :
    ∀ k, H ≤ ordinary^[k] n := by
  intro k
  by_cases hk : k ≤ s+r
  · exact (hf 0).trans (h.floor k hk)
  · rw [← Nat.sub_add_cancel (show s+r ≤ k by omega),iterate_add_apply,h.endpoint]
    exact hf _

theorem PreimageInterval.tree_exception (h : PreimageInterval y r s n)
    (hq : 256 ≤ q) (hr : 256*r ≤ q)
    (hf : ∀ k, treeFloor q r ≤ ordinary^[k] y)
    (hu : 2^(7*r)*y < 2*9^q) {z : ℤ}
    (hw : 1/(2*(q:ℝ)) < binaryPhase y - r*binaryAngle - z ∧
      binaryPhase y - r*binaryAngle - z < 5/(q:ℝ)) :
    TreeException q r y n := by
  have hy : 8*q ≤ y := (tree_floor_large hq r).2.trans (hf 0)
  obtain ⟨w,hphase⟩ := h.phase_window (by omega) hy hw
  have hb : n < 2*9^q := calc
    _ ≤ 3^r*n := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^s*y := h.right
    _ ≤ 2^(7*r)*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.high)
    _ < _ := hu
  have hl := h.full_floor hf
  have he := tree_floor_power_gap hq hr hb
  exact ⟨dyadic_of_one_sided_phase (by omega : 150 ≤ q) h.odd h.unit hb hphase,
    hl 0,hb,hl,⟨by have := Nat.odd_iff.mp h.odd; omega,
      fun k => he.trans_le (by exact_mod_cast hl k)⟩,s,h⟩

theorem escape_tree_target
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (hd : RotationDenominator q) (hq : 256 ≤ q)
    (hr : 256*r ≤ q) (hx : x 0 < treeFloor q r) :
    ∃ t, x t % 3 ≠ 0 ∧ ∀ n s, PreimageInterval (x t) r s n →
      TreeException q r (x t) n := by
  obtain ⟨t,hl,hb,hu,hf⟩ := escape_tail_minimum h ho hi hx
  have hs : ∀ j, 2^a (t+j)*x (t+(j+1)) = 3*x (t+j)+1 :=
    fun j => by rw [← add_assoc]; exact h _
  have htail (j k : ℕ) : treeFloor q r ≤ ordinary^[k] (x (t+j)) := by
    obtain ⟨l,he⟩ := ordinary_reaches_odd (x := fun v => x (t+v))
      (a := fun v => a (t+v)) hs (fun _ => ho _) j
    rw [← he,← iterate_add_apply]
    exact hl.trans (hf _)
  obtain ⟨i,hi',z,hw⟩ := phase_target_block (x := fun v => x (t+v))
    (a := fun v => a (t+v)) hs (fun _ => ho _) hd
    (fun j => (tree_floor_large hq r).1.trans (htail j 0)) (r*binaryAngle)
  have hsize := tree_root_block_bound (x := fun v => x (t+v)) (a := fun v => a (t+v))
    hs (fun _ => ho _) hr hb hi'
  refine ⟨t+i,?_,fun n s hp => hp.tree_exception hq hr (htail i) hsize hw⟩
  cases i with
  | zero => exact hu
  | succ i => rw [← add_assoc]; exact odd_successor_unit h _

theorem escape_dyadic_exception_tree
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (hd : RotationDenominator q) (hq : 256 ≤ q)
    (hr : 256*r ≤ q) (hx : x 0 < treeFloor q r) :
    ∃ t, ∃ S : Finset ℕ, S.card = 2^r ∧ ∀ n ∈ S, TreeException q r (x t) n := by
  obtain ⟨t,hu,ht⟩ := escape_tree_target h ho hi hd hq hr hx
  obtain ⟨S,hc,hs⟩ := odd_preimage_tree (ho t) hu r
  refine ⟨t,S,hc,fun n hn => ?_⟩
  obtain ⟨s,hp⟩ := hs n hn
  exact ht n s hp

theorem escape_dyadic_exception_cluster
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (hd : RotationDenominator q) (hq : 256 ≤ q)
    (hr : 256*r ≤ q) (hx : x 0 < treeFloor q r) :
    ∃ t s, 2*r ≤ s ∧ s ≤ 7*r ∧ ∃ S : Finset ℕ, 2^r ≤ (5*r+1)*S.card ∧
      ∀ n ∈ S, TreeException q r (x t) n ∧ PreimageInterval (x t) r s n := by
  obtain ⟨t,hu,ht⟩ := escape_tree_target h ho hi hd hq hr hx
  obtain ⟨s,hl,hb,S,hc,hs⟩ := common_preimage_cluster (ho t) hu r
  exact ⟨t,s,hl,hb,S,hc,fun n hn => ⟨ht n s (hs n hn),hs n hn⟩⟩

end FormalDerivativeCollatz
