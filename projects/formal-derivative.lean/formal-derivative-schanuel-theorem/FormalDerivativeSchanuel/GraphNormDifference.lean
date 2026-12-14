import FormalDerivativeSchanuel.GraphSharedReading

/-! The first and mixed second derivatives of a nonzero difference
of squared moduli rule out cancellation in both coordinates. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent Complex
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem difference_partial_zero (D : Derivation ℤ ℂ ℂ) {S : Set ℂ} {x y : ℂ}
    (hbar : ∀ s ∈ S, D (conj s) = 0) (hdir : ∀ s ∈ S, D s = 0 ∨ D s = 1)
    (hx : x ∈ graphClosure S) (hy : y ∈ graphClosure S)
    (ha : IsAlgebraic ℚ (x * conj x - y * conj y))
    (hn : x * conj x - y * conj y ≠ 0) : D x = 0 ∧ D y = 0 := by
  have h := kills_graphClosure D (S := ∅) (by simp) (algebraic_mem_graphClosure ha _)
  rw [map_sub,sub_eq_zero] at h
  have h2 := congrArg (reflected D) h
  rw [mixed_normSq D hbar hdir hx,mixed_normSq D hbar hdir hy,ofReal_inj] at h2
  rw [Derivation.leibniz,Derivation.leibniz,(mixed_graph_zero D hbar hdir hx).1,
    (mixed_graph_zero D hbar hdir hy).1,smul_zero,smul_zero,zero_add,zero_add,
    smul_eq_mul,smul_eq_mul] at h
  have h1 := congrArg normSq h
  rw [map_mul,map_mul,normSq_conj,normSq_conj,← h2] at h1
  have hne : normSq x - normSq y ≠ 0 := by
    rwa [mul_conj,mul_conj,← ofReal_sub,Ne,ofReal_eq_zero] at hn
  have hz : (normSq x - normSq y) * normSq (D x) = 0 := by
    rw [sub_mul,h1,sub_self]
  have h0 := (mul_eq_zero.mp hz).resolve_left hne
  exact ⟨normSq_eq_zero.mp h0,normSq_eq_zero.mp (h2.symm.trans h0)⟩

theorem difference_delete {S : Set ℂ} {x y s : ℂ}
    (hx : x ∈ graphClosure S) (hy : y ∈ graphClosure S)
    (ha : IsAlgebraic ℚ (x * conj x - y * conj y))
    (hn : x * conj x - y * conj y ≠ 0) (hs : s ∈ S)
    (hfree : s ∉ graphClosure ((S \ {s}) ∪ conj '' S)) :
    x ∈ graphClosure (S \ {s}) ∧ y ∈ graphClosure (S \ {s}) := by
  obtain ⟨D,hd,hkill⟩ := exists_graph_partial hfree
  have hbar (a : ℂ) (h : a ∈ S) : D (conj a) = 0 := hkill _ (.inr ⟨a,h,rfl⟩)
  have hdir (a : ℂ) (h : a ∈ S) : D a = 0 ∨ D a = 1 := by
    by_cases he : a = s
    · exact .inr (he.symm ▸ hd)
    exact .inl (hkill _ (.inl ⟨h,he⟩))
  obtain ⟨hx0,hy0⟩ := difference_partial_zero D hbar hdir hx hy ha hn
  have drop (u : ℂ) (hu : u ∈ graphClosure S) (hz : D u = 0) :
      u ∈ graphClosure (S \ {s}) := by
    by_contra h
    have hm : u ∈ graphClosure (insert s (S \ {s})) := by
      rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hs]
      exact hu
    have he : D s = 0 := by
      refine kills_graphClosure D (fun a ha' => ?_) (Matroid.mem_closure_insert h hm)
      rcases ha' with rfl|ha'
      · exact hz
      · exact hkill _ (.inl ha')
    exact zero_ne_one (he.symm.trans hd)
  exact ⟨drop x hx hx0,drop y hy hy0⟩

end FormalDerivativeSchanuel.GraphHermitian
