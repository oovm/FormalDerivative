import FormalDerivativeCollatz.CoupledExitRoot

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1200000

/-- 一次全奇来源的判定只需剥去最大三幂，再检查唯一候选是否为出口。 -/
theorem exitRoot_iff_factor {z m w : ℕ} (hz : SectionExit z) (he : 2*z+1 = 3^m*w)
    (hw : w%3 ≠ 0) :
    ExitRoot z ↔ m < 2 ∨ ¬SectionExit (2^m*w-1) := by
  have hp : 0 < w := by omega
  have ht : 0 < 2^m*w := by positivity
  have ho : w%2 = 1 := by
    have h : (3^m*w)%2 = w%2 := by simp [Nat.mul_mod,Nat.pow_mod]
    omega
  constructor
  · intro hr
    by_cases hm : m < 2
    · exact Or.inl hm
    right
    intro hx
    have hu := oddExitRun_of_factor hx (by omega : 2 ≤ m) (Nat.sub_add_cancel ht) ho
    have hs := (hx.odd_return (by omega : 2 ≤ m) (Nat.sub_add_cancel ht) ho).2.1
    exact hr.2 ⟨_,_,hu,by omega⟩
  intro ha
  refine ⟨hz,?_⟩
  rintro ⟨x,k,hx,hz'⟩
  obtain ⟨v,hv,hu,_,hc⟩ := hx.factor
  rw [hz',he] at hu
  have bound {a b u v : ℕ} (eq : 3^a*u = 3^b*v) (hn : u%3 ≠ 0) : b ≤ a := by
    by_contra! hl
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    rw [hd,pow_add,pow_succ,mul_assoc,mul_assoc] at eq
    have hv' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^a) eq
    exact hn (Nat.mod_eq_zero_of_dvd (by rw [hv']; exact dvd_mul_right _ _))
  have eq := le_antisymm (bound hu.symm hc) (bound hu hw)
  subst k
  have hv' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^m) hu
  subst v
  rcases ha with hm|hm
  · exact hm.not_ge hx.length
  rw [← hv,Nat.add_sub_cancel] at hm
  exact hm hx.start

/-- 出口必由深度二的历史支持；模九余七连这一层都不满足。 -/
theorem SectionExit.not_seven {x : ℕ} (hx : SectionExit x) : x%9 ≠ 7 := by
  have hp := hx.spec.1
  obtain ⟨d,hd,_,h⟩ := hx
  obtain ⟨s,hs,ha⟩ := h 2 (by omega) (by decide)
  obtain ⟨u,hu,he,ho⟩ := (arrival_iff_binary (by omega : 0 < 2*x)).mp
    (ha.extend (show s ≤ 3 by omega))
  have test : ∀ j : Fin 8, oddSteps 3 j.val = 2 → shortcut^[3] j.val ≠ 5 := by decide
  have hn : shortcut^[3] u ≠ 5 := test ⟨u,hu⟩ ho
  omega

/-- 两个出口可同时没有全奇相邻来源。这里指定最大三幂剥离后
两个唯一候选分别模九余三、余七。 -/
theorem exitRoot_pair_of_residue {x m w : ℕ} (hx : SectionExit x) (hy : SectionExit (3*x+1))
    (he : 2*x+1 = 3^m*w) (hr : (2^m*w)%9 = 4) :
    ExitRoot x ∧ ExitRoot (3*x+1) := by
  have hw : w%3 ≠ 0 := by
    intro h
    have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) (2^m)
    omega
  have ht : 2*(3*x+1)+1 = 3^(m+1)*w := by rw [pow_succ',mul_assoc,← he]; ring
  constructor
  · apply (exitRoot_iff_factor hx he hw).mpr
    right
    intro h
    have := h.spec.2.1
    omega
  apply (exitRoot_iff_factor hy ht hw).mpr
  right
  intro h
  have hn := h.not_seven
  rw [pow_succ',mul_assoc] at hn
  omega

end FormalDerivativeCollatz.Coupling
