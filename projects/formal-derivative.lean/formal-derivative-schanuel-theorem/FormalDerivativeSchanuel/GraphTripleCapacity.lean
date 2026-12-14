import FormalDerivativeSchanuel.GraphEnergyFold

/-! Three separated readings cannot be supported by any two
parameters, even over an infinite algebraic base. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem one_parameter_exchange {B : Set ℂ} {x a : ℂ}
    (hx : x ∉ graphClosure B) (h : x ∈ graphClosure (insert a B)) :
    graphClosure (insert a B) ⊆ graphClosure (insert x B) := by
  apply graphClosure_trans
  exact Set.insert_subset (Matroid.mem_closure_insert hx h)
    (Set.Subset.trans (Set.subset_insert _ _) ((matroid ℚ ℂ).subset_closure _))

theorem two_parameters_exchange {B : Set ℂ} {x a b : ℂ} (hx : x ∉ graphClosure B)
    (h : x ∈ graphClosure (insert a (insert b B))) :
    ∃ c, graphClosure (insert a (insert b B)) ⊆ graphClosure (insert c (insert x B)) := by
  by_cases hm : x ∈ graphClosure (insert b B)
  · refine ⟨a,graphClosure_trans ?_⟩
    have hs : insert a (insert x B) ⊆ graphClosure (insert a (insert x B)) :=
      (matroid ℚ ℂ).subset_closure _
    refine Set.insert_subset (hs (Set.mem_insert _ _)) ?_
    exact ((matroid ℚ ℂ).subset_closure _).trans ((one_parameter_exchange hx hm).trans
      ((matroid ℚ ℂ).closure_subset_closure (Set.subset_insert _ _)))
  refine ⟨b,?_⟩
  rw [Set.insert_comm b x]
  exact one_parameter_exchange hm h

theorem triple_capacity {B : Set ℂ} {x y z a b : ℂ}
    (hx : x ∉ graphClosure B) (hy : y ∉ graphClosure (insert x B))
    (hz : z ∉ graphClosure (insert y (insert x B)))
    (h₁ : x ∈ graphClosure (insert a (insert b B)))
    (h₂ : y ∈ graphClosure (insert a (insert b B)))
    (h₃ : z ∈ graphClosure (insert a (insert b B))) : False := by
  obtain ⟨c,hc⟩ := two_parameters_exchange hx h₁
  exact hz (one_parameter_exchange hy (hc h₂) (hc h₃))

end FormalDerivativeSchanuel.GraphHermitian
