import FormalDerivativeCollatz.PrimitiveCycle

/-! 首次重复给出一个内部互异的闭合段。输入偏导和所有加一修正
都来自这一个原始周期，因此全周期的高度界可以直接使用。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem primitive_cycle_of_repeat {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : ¬ Injective x) :
    ∃ (c : PrimitiveCycle) (i : ℕ), c.x = (fun t => x (i+t)) ∧ c.a = (fun t => a (i+t)) := by
  classical
  have he : ∃ j, ∃ i < j, x j = x i := by
    unfold Injective at hi
    push Not at hi
    obtain ⟨u,v,huv,hne⟩ := hi
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨v,u,hlt,huv.symm⟩
    · exact ⟨u,v,hlt,huv⟩
  let j := Nat.find he
  obtain ⟨i,hij,hh⟩ := Nat.find_spec he
  change i < j at hij
  change x j = x i at hh
  have hmin (v : ℕ) (hv : v < j) (u : ℕ) (hu : u < v) (eq : x v = x u) : False :=
    Nat.find_min he hv ⟨u,hu,eq⟩
  refine ⟨⟨fun t => x (i+t),fun t => a (i+t),j-i,
    fun t => h (i+t),fun t => ho (i+t),by omega,?_,?_⟩,i,rfl,rfl⟩
  · rwa [Nat.add_sub_of_le hij.le]
  · intro u hu v hv heq
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    rcases lt_trichotomy u v with huv|huv|huv
    · exact (hmin (i+v) (by omega) (i+u) (by omega) heq.symm).elim
    · exact huv
    · exact (hmin (i+u) (by omega) (i+v) (by omega) heq).elim

end FormalDerivativeCollatz
