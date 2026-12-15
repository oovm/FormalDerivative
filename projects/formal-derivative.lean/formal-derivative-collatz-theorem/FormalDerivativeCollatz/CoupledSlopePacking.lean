import FormalDerivativeCollatz.CoupledSlopeFresh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The source bound requires only a first contact. -/
theorem FreshMeeting.source_bound {x t v s : ℕ} {c : ℝ} (h : FreshMeeting x t v s)
    (hx : 0 < x) (hv : 0 < v) (hc : c ≤ gain v s - gain x t) :
    v ≤ ⌈exp (log x + joinError 0 - c)⌉₊ := by
  have hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t) :=
    h.simple.1.mono Set.Iio_subset_Iic_self
  have hf : ∀ j < t, 32^0 ≤ shortcut^[j] x := fun j _ =>
    by simpa using (show 1 ≤ shortcut^[j] x from shortcut_pos_iterate hx j)
  have hb : (v : ℝ) ≤ exp (log x + joinError 0 - c) := by
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < v)).mp
    rw [← clockForm_eq_gain, meet_error_balance h.1.symm] at hc
    linarith [pathError_tail hx hi hf, (pathError_between hv s).1]
  exact_mod_cast hb.trans (Nat.le_ceil _)

/-- One bit separates the two possible first contacts for a given pair. -/
def EarlierFresh (x v t : ℕ) : Prop := ∃ a b : ℕ, a < t ∧ FreshMeeting x a v b

theorem FreshMeeting.same_slot {x v t s i j : ℕ}
    (h : FreshMeeting x t v s) (k : FreshMeeting x i v j)
    (hl : EarlierFresh x v t ↔ EarlierFresh x v i) : t = i ∧ s = j := by
  rcases lt_trichotomy t i with ht|ht|ht
  · obtain ⟨a, b, ha, hh⟩ := hl.mpr ⟨t, s, ht, h⟩
    exact (no_three_fresh hh h k ha ht).elim
  · subst i
    rcases le_total s j with hs|hs
    · exact ⟨rfl, (k.2 t le_rfl s hs h.1).2⟩
    exact ⟨rfl, (h.2 t le_rfl j hs k.1).2.symm⟩
  · obtain ⟨a, b, ha, hh⟩ := hl.mp ⟨i, j, ht, k⟩
    exact (no_three_fresh hh k h ha ht).elim

/-- A uniform weak counting bound for all clocks, including periodic
reference orbits. The triples are ordered as source, main time, source time. -/
theorem fresh_competition_count {x : ℕ} (hx : 0 < x) (c : ℝ)
    (A : Finset (ℕ × ℕ × ℕ))
    (ha : ∀ p ∈ A, 0 < p.1 ∧ FreshMeeting x p.2.1 p.1 p.2.2 ∧
      c ≤ gain p.1 p.2.2 - gain x p.2.1) :
    A.card ≤ 2 * ⌈exp (log x + joinError 0 - c)⌉₊ := by
  classical
  let B := ⌈exp (log x + joinError 0 - c)⌉₊
  let code := fun p : ℕ × ℕ × ℕ => (decide (EarlierFresh x p.1 p.2.1), p.1-1)
  have hu : Set.InjOn code A := by
    rintro ⟨v,t,s⟩ hp ⟨w,i,j⟩ hq he
    obtain ⟨hv,h,_⟩ := ha _ hp
    obtain ⟨hw,k,_⟩ := ha _ hq
    simp only [code, Prod.mk.injEq, decide_eq_decide] at he
    change 0 < v at hv
    change 0 < w at hw
    have h₁ := he.2
    have : w = v := by omega
    subst w
    obtain ⟨rfl,rfl⟩ := h.same_slot k he.1
    rfl
  have hs : A.image code ⊆ (univ : Finset Bool) ×ˢ range B := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    obtain ⟨hv,h,hc⟩ := ha _ hp
    have hl : p.1 ≤ B := h.source_bound hx hv hc
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (show p.1-1 < B by omega)⟩
  have hb := card_le_card hs
  rw [card_image_of_injOn hu, card_product, card_range] at hb
  exact hb

end FormalDerivativeCollatz.Coupling
