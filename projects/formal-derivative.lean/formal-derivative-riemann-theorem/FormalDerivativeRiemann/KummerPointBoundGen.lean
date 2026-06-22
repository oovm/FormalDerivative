import FormalDerivativeRiemann.KummerWVanishGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 从非零辅助函数到仿射曲线点数上界（逻辑块 S74）

若 `W≠0`、`D` 非常数且平方自由，则 S64 给出 `N=normM(W)≠0`。
S65 说明每个满足 `y^m=D(x)` 且 `W(x,y)=0` 的点都有 `N(x)=0`。
因此消失点的底 `x` 都属于有限集 `N.roots.toFinset`，每个 `x` 上至多
`m` 个 `y`。本块给出按底点计数的有限集合估计与总点数上界

`#{(x,y)∈F² | y^m=D(x) ∧ W(x,y)=0} ≤ m·N.natDegree`。

这里只处理仿射点，不添加无穷远点；也尚未代入 Bombieri 的参数尺度。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 固定 `x` 上的曲线点 `y` 至多 `m` 个。 -/
theorem card_fiber_le_m (m : ℕ) (hm : 0 < m) (D : F[X]) (x : F) :
    (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card ≤ m := by
  have hne : (Polynomial.X ^ m - Polynomial.C (D.eval x) : F[X]) ≠ 0 := by
    intro h
    have hdeg := natDegree_X_pow_sub_C (n := m) (D.eval x)
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hroots : (Finset.univ.filter (fun y : F => y ^ m = D.eval x))
      ⊆ (Polynomial.X ^ m - Polynomial.C (D.eval x)).roots.toFinset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp [hy.2]
  exact (Finset.card_le_card hroots).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _) |>.trans
      (natDegree_X_pow_sub_C (n := m) (D.eval x)).le)

/-- 消失点的底 `x` 必为非零范数的根。 -/
theorem eval_normM_eq_zero_of_mem_vanishing
    (m : ℕ) (hm : 0 < m) (D : F[X]) (W : CFuncM m D)
    {x y : F} (hy : y ^ m = D.eval x) (hW : cfuncMEval W x y = 0) :
    (normM m D (cfuncMPoly W)).eval x = 0 :=
  eval_normM_eq_zero_of_cfuncMEval_eq_zero m hm D W hy hW

/-- **仿射消失点数上界**：`≤m·deg normM(W)`。 -/
theorem card_vanishing_le_mul_natDegree_normM
    (m : ℕ) (hm : 0 < m) (D : F[X]) (W : CFuncM m D)
    {N : F[X]} (hN : N ≠ 0)
    (hroot : ∀ {x y : F}, y ^ m = D.eval x → cfuncMEval W x y = 0 → N.eval x = 0) :
    (Finset.univ.filter (fun p : F × F =>
      p.2 ^ m = D.eval p.1 ∧ cfuncMEval W p.1 p.2 = 0)).card
      ≤ m * N.natDegree := by
  classical
  let Z : Finset (F × F) := Finset.univ.filter (fun p : F × F =>
    p.2 ^ m = D.eval p.1 ∧ cfuncMEval W p.1 p.2 = 0)
  let X : Finset F := N.roots.toFinset
  have hmaps : ∀ p ∈ Z, p.1 ∈ X := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have heval : N.eval p.1 = 0 := hroot hp.2.1 hp.2.2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hN, Polynomial.IsRoot.def]
    exact heval
  have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Z)
    (t := X) (fun p hp => hmaps p hp)
  rw [hcard]
  have hfiber : ∀ x ∈ X, #{p ∈ Z | p.1 = x} ≤ m := by
    intro x _
    let Zx : Finset (F × F) := Finset.univ.filter (fun p : F × F =>
      p.1 = x ∧ p.2 ^ m = D.eval x ∧ cfuncMEval W p.1 p.2 = 0)
    have hZx : Zx = Z.filter (fun p => p.1 = x) := by
      ext p
      simp only [Zx, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpx, hcurve, hW⟩
        have hcurve' : p.2 ^ m = D.eval p.1 := by rw [hpx]; exact hcurve
        exact ⟨⟨hcurve', hW⟩, hpx⟩
      · rintro ⟨⟨hcurve, hW⟩, hpx⟩
        have hcurve' : p.2 ^ m = D.eval x := by rw [← hpx]; exact hcurve
        exact ⟨hpx, hcurve', hW⟩
    have hsub : Zx.card ≤ (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card := by
      have himage : Zx.image Prod.snd
          ⊆ Finset.univ.filter (fun y : F => y ^ m = D.eval x) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        exact hp.2.2.1
      have hinj : Set.InjOn Prod.snd (Zx : Set (F × F)) := by
        intro p hp q hq heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        apply Prod.ext
        · exact hp.2.1.trans hq.2.1.symm
        · exact heq
      calc
        Zx.card = (Zx.image Prod.snd).card := by
          rw [Finset.card_image_of_injOn hinj]
        _ ≤ (Finset.univ.filter (fun y : F => y ^ m = D.eval x)).card :=
          Finset.card_le_card himage
    rw [← hZx]
    exact hsub.trans (card_fiber_le_m m hm D x)
  calc
    ∑ x ∈ X, #{p ∈ Z | p.1 = x} ≤ ∑ _x ∈ X, m :=
      Finset.sum_le_sum hfiber
    _ = X.card * m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N.natDegree * m := by
      exact Nat.mul_le_mul_right m ((Multiset.toFinset_card_le _).trans
        (Polynomial.card_roots' N))
    _ = m * N.natDegree := Nat.mul_comm _ _

/-- 平方自由非常数 `D` 下，非零 `W` 的消失点数上界。 -/
theorem card_vanishing_le_normM_of_squarefree
    (m : ℕ) (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hDunit : ¬ IsUnit D)
    (hsf : Squarefree D) {W : CFuncM m D} (hW : W ≠ 0) :
    (Finset.univ.filter (fun p : F × F =>
      p.2 ^ m = D.eval p.1 ∧ cfuncMEval W p.1 p.2 = 0)).card
      ≤ m * (normM m D (cfuncMPoly W)).natDegree := by
  apply card_vanishing_le_mul_natDegree_normM m hm D W
    (normM_cfuncM_ne_zero_of_squarefree m hm hD0 hDunit hsf hW)
  intro x y hy hWzero
  exact eval_normM_eq_zero_of_mem_vanishing m hm D W hy hWzero

end Kummer
end FormalDerivativeRiemann
