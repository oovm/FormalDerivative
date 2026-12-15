import FormalDerivativeCollatz.CoupledPeakBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- For one prescribed target, any right prefix of length s can be followed
    by any prescribed left continuation from s to m, without changing the clocks. -/
theorem WordScale.mixed_words {X A q m : ℕ} (h : WordScale X A q)
    (hm : wordCost m ≤ q) :
    ∃ Y : Finset ℕ, Y.card = 2^(q-wordCost m) ∧ ∀ y ∈ Y,
      ∀ s ≤ m, ∀ g : Fin s → Fin 2, ∀ f : Fin m → Fin 2, ∃ u : ℕ,
        BranchPoint A (4*(gridOrder X).sqrt) q u ∧
        FineFirst (u+1) (A+7*q+4*(gridOrder X).sqrt) ∧
        oddSteps (A+7*q+4*(gridOrder X).sqrt) (u+1) = q ∧
        ordinary^[A+8*wordCost m] (u+1) = y ∧
        inputWord s (shortcut^[A] (u+1)) = g ∧
        ∀ i : Fin m, s ≤ i.val → inputWord m (shortcut^[A] u) i = f i := by
  obtain ⟨Y,hY,hy⟩ := h.targets hm
  refine ⟨Y,hY,?_⟩
  intro y hr s hs g f
  obtain ⟨n,hn⟩ := (affine_word_bijective s 1 0).2 g
  let x := 1+3^0*n.val
  have hx : 0 < x := by unfold x; omega
  let F : Fin m → Fin 2 := fun i => if i.val < s then inputWord m (3^A*x-1) i else f i
  obtain ⟨u,hu,he⟩ := hy y hr F
  refine ⟨u,hu.branch,hu.first,hu.odds,he,?_,?_⟩
  · obtain ⟨w,hw,_,hp,_⟩ := hu.branch
    rw [hw,shortcut_even_run]
    refine Eq.trans ((word_prefix_iff hp hx A s).mp ?_) hn
    rw [← (shifted_odd_run A hw).1,Nat.add_sub_cancel]
    funext i
    have e := congrFun hu.word (⟨i.val,i.isLt.trans_le hs⟩ : Fin m)
    simp only [F,if_pos i.isLt] at e
    exact e
  · intro i hi
    rw [hu.word]
    exact if_neg (by omega : ¬i.val < s)

end FormalDerivativeCollatz.Coupling
