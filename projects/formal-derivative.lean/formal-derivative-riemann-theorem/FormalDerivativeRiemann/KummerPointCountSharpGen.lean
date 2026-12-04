import FormalDerivativeRiemann.KummerAuxAssemblyGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 含全部 `m` 次单位根时的锐利曲线点数界（逻辑块 S80）

假设 `R` 是 `m` 个不同的 `m` 次单位根。对 `D(x)≠0`，只要方程
`y^m=D(x)` 有一个解 `y₀`，`ζ↦ζy₀` 就给出 `m` 个不同解；结合每纤维
至多 `m` 个点，得到“非空即满纤维”。

若 `W` 在满纤维的 `m` 个点上全零，则 `g(Y)=Σ_j W_j(x)Y^j` 有 `m` 个
不同根且 `deg g<m`，所以 `g=0`，从而每个 `W_j(x)=0`。选非零分量
`P=W_j`，满纤维的底点数至多 `deg P`。非零 `D(x)=0` 的分支底点至多 `d` 个。
因此

`#曲线点 ≤ m·deg P+d ≤ B+d`，

其中 `B` 是各列权重的统一上界（`m·deg P≤B`）。
这消除了 S74 粗界中多余的整体因子 `m`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 底点 `x` 上的仿射纤维。 -/
noncomputable def kummerFiber (m : ℕ) (D : F[X]) (x : F) : Finset F :=
  Finset.univ.filter (fun y : F => y ^ m = D.eval x)

/-- 非零底值上，纤维非空且有全部单位根时，其基数为 `m`。 -/
theorem card_kummerFiber_eq_m_of_nonempty
    {m : ℕ} (hm : 0 < m) {D : F[X]} {x : F} (hx : D.eval x ≠ 0)
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1)
    (hne : (kummerFiber m D x).Nonempty) :
    (kummerFiber m D x).card = m := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀eq : y₀ ^ m = D.eval x := by
    rw [kummerFiber, Finset.mem_filter] at hy₀
    exact hy₀.2
  have hy₀ne : y₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hy₀eq
    exact hx hy₀eq.symm
  let f : F → F := fun ζ => ζ * y₀
  have hsub : R.image f ⊆ kummerFiber m D x := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨ζ, hζ, rfl⟩ := hy
    rw [kummerFiber, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [mul_pow, hRroot ζ hζ, one_mul, hy₀eq]
  have hinj : Set.InjOn f R := by
    intro ζ hζ η hη hzeq
    exact mul_right_cancel₀ hy₀ne hzeq
  have hcardimg : (R.image f).card = m := by
    rw [Finset.card_image_of_injOn hinj, hRcard]
  have hle : m ≤ (kummerFiber m D x).card := by
    calc
      m = (R.image f).card := hcardimg.symm
      _ ≤ (kummerFiber m D x).card := Finset.card_le_card hsub
  exact le_antisymm (card_fiber_le_m m hm D x) hle

/-- 纤维点数的逐点估计：满纤维贡献 `m`，`D(x)=0` 至多贡献 `1`。 -/
theorem card_kummerFiber_le_indicator
    {m : ℕ} (hm : 0 < m) {D : F[X]} {x : F}
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    (kummerFiber m D x).card
      ≤ m * (if (kummerFiber m D x).card = m then 1 else 0)
        + (if D.eval x = 0 then 1 else 0) := by
  classical
  by_cases hDx : D.eval x = 0
  · have hfib : kummerFiber m D x ⊆ {0} := by
      intro y hy
      rw [kummerFiber, Finset.mem_filter] at hy
      rw [Finset.mem_singleton]
      exact pow_eq_zero_iff hm.ne' |>.mp (hy.2.trans hDx)
    have hcard : (kummerFiber m D x).card ≤ 1 := by
      simpa using Finset.card_le_card hfib
    rw [if_pos hDx]
    split_ifs <;> omega
  · rw [if_neg hDx]
    by_cases hfull : (kummerFiber m D x).card = m
    · rw [if_pos hfull]
      omega
    · have hempty : ¬(kummerFiber m D x).Nonempty := by
        intro hne
        exact hfull (card_kummerFiber_eq_m_of_nonempty hm hDx hRcard hRroot hne)
      have hzero : (kummerFiber m D x).card = 0 := by
        simp only [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.card_empty]
      rw [hzero]
      simp only [Nat.zero_eq, if_neg (by omega : (0 : ℕ) ≠ m), mul_zero,
        Nat.add_zero]
      exact Nat.zero_le _

/-- 若 `W` 在基数为 `m` 的纤维上全消失，则其每个分量在该底点为零。 -/
theorem components_eq_zero_of_full_fiber
    {m : ℕ} (hm : 0 < m) {D : F[X]} (W : CFuncM m D) {x : F}
    (hfull : (kummerFiber m D x).card = m)
    (hvan : ∀ y ∈ kummerFiber m D x, cfuncMEval W x y = 0)
    (j : Fin m) : (W.A j).eval x = 0 := by
  classical
  let g : F[X] := (cfuncMPoly W).map (Polynomial.evalRingHom x)
  have hgdeg : g.natDegree < m :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (natDegree_cfuncMPoly_lt hm W)
  by_cases hg0 : g = 0
  · have hcoeff := congrArg (fun p : F[X] => p.coeff j.val) hg0
    simpa [g, Polynomial.coeff_map, coeff_cfuncMPoly] using hcoeff
  · have hroots : kummerFiber m D x ⊆ g.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def]
      rw [eval_map_cfuncMPoly m D W x y]
      exact hvan y hy
    have hcard : m ≤ g.roots.toFinset.card := by
      rw [← hfull]
      exact Finset.card_le_card hroots
    have hlt : g.roots.toFinset.card < m :=
      (Multiset.toFinset_card_le _).trans_lt
        ((Polynomial.card_roots' g).trans_lt hgdeg)
    exact False.elim (by omega)

/-- **锐利总点数界**：`#曲线点≤m·deg P+d≤B+d`。 -/
theorem card_kummerAffineCurvePoints_le_weight_add_d
    {m d B : ℕ} (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1)
    (W : CFuncM m D) (hWne : W ≠ 0)
    (hvan : ∀ x y : F, y ^ m = D.eval x → cfuncMEval W x y = 0)
    (hWweight : ∀ j : Fin m, kummerWeight d m j.val (W.A j) ≤ B) :
    (kummerAffineCurvePoints m D).card ≤ B + d := by
  classical
  let S := kummerAffineCurvePoints m D
  let Xfull := Finset.univ.filter (fun x : F => (kummerFiber m D x).card = m)
  let Xzero := Finset.univ.filter (fun x : F => D.eval x = 0)
  have hfib_eq : ∀ x : F, (S.filter (fun p : F × F => p.1 = x)).card
      = (kummerFiber m D x).card := by
    intro x
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [kummerFiber, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hp1 := Finset.mem_filter.mp hp.1
      have hpx : p.1 = x := hp.2
      rw [← hpx]
      exact hp1.2
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    · intro y hy
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [kummerFiber, Finset.mem_filter] at hy
        exact hy.2⟩, rfl⟩
  have hsplit : S.card = ∑ x : F, (S.filter (fun p : F × F => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)
  have hsum : S.card ≤ m * Xfull.card + Xzero.card := by
    calc
      S.card = ∑ x : F, (kummerFiber m D x).card := by
        rw [hsplit]
        exact Finset.sum_congr rfl (fun x _ => hfib_eq x)
      _ ≤ ∑ x : F, (m * (if (kummerFiber m D x).card = m then 1 else 0)
            + (if D.eval x = 0 then 1 else 0)) :=
        Finset.sum_le_sum (fun x _ => card_kummerFiber_le_indicator hm hRcard hRroot)
      _ = m * Xfull.card + Xzero.card := by
        rw [Finset.sum_add_distrib]
        congr 1
        · calc
            (∑ x : F, m * (if (kummerFiber m D x).card = m then 1 else 0))
                = m * ∑ x : F, (if (kummerFiber m D x).card = m then 1 else 0) := by
              rw [Finset.mul_sum]
            _ = m * Xfull.card := by
              rw [Finset.sum_boole]
              simp [Xfull]
        · simp [Xzero, Finset.sum_boole]
  obtain ⟨j, hj⟩ : ∃ j : Fin m, W.A j ≠ 0 := by
    by_contra h
    push Not at h
    apply hWne
    apply CFuncM.ext
    exact h
  have hfullroot : ∀ x ∈ Xfull, (W.A j).eval x = 0 := by
    intro x hx
    have hfull : (kummerFiber m D x).card = m := (Finset.mem_filter.mp hx).2
    apply components_eq_zero_of_full_fiber hm W hfull (fun y hy => hvan x y (by
      rw [kummerFiber, Finset.mem_filter] at hy
      exact hy.2)) j
  have hXfullsub : Xfull ⊆ (W.A j).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hj, Polynomial.IsRoot.def]
    exact hfullroot x hx
  have hXfullcard : Xfull.card ≤ (W.A j).natDegree :=
    (Finset.card_le_card hXfullsub).trans (Multiset.toFinset_card_le _ |>.trans
      (Polynomial.card_roots' (W.A j)))
  have hXzero : Xzero.card ≤ d := by
    have hsub : Xzero ⊆ D.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot.def]
      exact hx.2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' D).trans_eq hD))
  have hdegP : m * (W.A j).natDegree ≤ B := by
    have hw := hWweight j
    unfold kummerWeight at hw
    omega
  calc
    S.card ≤ m * Xfull.card + Xzero.card := hsum
    _ ≤ m * (W.A j).natDegree + d := by
      have h1 := Nat.mul_le_mul_left m hXfullcard
      omega
    _ ≤ B + d := by omega

end Kummer
end FormalDerivativeRiemann
