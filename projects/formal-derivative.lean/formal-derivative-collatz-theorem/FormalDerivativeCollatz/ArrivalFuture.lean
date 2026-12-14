import FormalDerivativeCollatz.ArrivalLift

/-! The same endpoint is an exact first arrival and realizes any prescribed
finite positive word. The scale depends on the word; the path is shared. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem exact_arrival_future {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (B : ℕ) :
    ∃ p y : ℕ, B < p ∧ 8*y = 23*3^(5*p)+1 ∧ ExactArrival p y ∧
      HistoryPeak y ∧ Realizes w y := by
  by_cases hn : w = []
  · subst w
    obtain ⟨p,y,hp,_,he,ha,hb,_⟩ := arrival_every_odd_class (show Odd 1 by decide) 1 B
    exact ⟨p,y,hp,he,ha,hb,trivial⟩
  obtain ⟨c,_,ho,hr⟩ := realizes_class hn hw
  obtain ⟨p,y,hp,_,he,ha,hb,hm⟩ := arrival_every_odd_class ho (w.sum+1) B
  exact ⟨p,y,hp,he,ha,hb,(hr y).mpr hm⟩

theorem exact_arrival_same_orbit {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (B : ℕ) :
    ∃ p > B, ∃ x a : ℕ → ℕ,
      (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
      x 0 + 1 = 23*2^(5*p-2) ∧ (∀ j < 5*p, x j < 2*3^(5*p)) ∧
      2*3^(5*p) ≤ x (5*p) ∧ HistoryPeak (x (5*p)) ∧ branchBlock a (5*p) w.length = w := by
  obtain ⟨p,y,hp,he,ha,hb,hr⟩ := exact_arrival_future hw B
  obtain ⟨x,a,h,ho,hs,hx,hl⟩ := arrival_family_path (by omega) he ha.2.1
  subst y
  exact ⟨p,hp,x,a,h,ho,hs,hl,ha.1,hb,realizes_word_unique_of_odd _ w _ (ho _)
    (realizes_branchBlock x a h ho _ _) hr (branchBlock_length _ _ _)⟩

theorem exact_arrival_long_growth (N B : ℕ) :
    ∃ p > B, ∃ x a : ℕ → ℕ,
      (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
      (∀ j < 5*p, x j < 2*3^(5*p)) ∧ 2*3^(5*p) ≤ x (5*p) ∧
      HistoryPeak (x (5*p)) ∧
      ∀ j < N, a (5*p+j) = 1 ∧ x (5*p+j) < x (5*p+j+1) := by
  obtain ⟨p,hp,x,a,h,ho,_,hl,hy,hb,he⟩ := exact_arrival_same_orbit
    (w := List.replicate N 1) (by intro b hb; simp at hb; omega) B
  rw [List.length_replicate] at he
  have aux (k i : ℕ) (hw : branchBlock a i k = List.replicate k 1) :
      ∀ j < k, a (i+j) = 1 := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [branchBlock,List.replicate_succ,List.cons.injEq] at hw
      rintro (_|j) hj
      · exact hw.1
      rw [show i+j.succ = i+1+j by omega]
      exact ih _ hw.2 j (by omega)
  refine ⟨p,hp,x,a,h,ho,hl,hy,hb,fun j hj => ?_⟩
  have ha := aux _ _ he j hj
  have hs := h (5*p+j)
  rw [ha,pow_one] at hs
  exact ⟨ha,by omega⟩

end FormalDerivativeCollatz
