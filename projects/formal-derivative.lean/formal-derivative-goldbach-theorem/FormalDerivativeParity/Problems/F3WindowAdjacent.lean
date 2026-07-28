import FormalDerivativeParity.Problems.F3WindowPairIdentity

/-!
# 相邻窗口恒等式与 Jacobi 和的消失阶化简

两块新接口（用户裁定 2026-12-08，主攻"再匹配一位要付出多少"）：

* `targetJacobiSum_eq_phase_mul`：若 $F\equiv T^tu\pmod{T^r}$（$u$ 可逆），则
$$J_F(\chi,\psi)=(\chi^{-1}\psi)(u)\,J_{T^t}(\chi,\psi),$$
同一消失阶的目标共用一个基础和，差异集中在明确的相位上；

* `negPairCount_adjacent`：相邻两层负配对计数之差
$$\varphi_{r+1}N_{r+1}-\varphi_rN_r
=\sum_{\chi\ \text{不经过 }R_r}\chi(-1)A_{n-1}(\chi)\overline{A_n(\chi)},$$
其中"不经过"即不在拉回 $\psi\mapsto\psi\circ\pi$ 的像中（导子恰为 $T^{r+1}$）。
左边是多指定一位后、既有表示在三个下一位中比平均多拿或少拿的量。

这里只有恒等式；带符号抵消仍未证明。
-/

noncomputable section

set_option linter.style.haveILetI false

namespace GoldbachWindow

open Polynomial

attribute [local instance] Classical.propDecidable

/-- 自然投影 $\pi:R_{r+1}\twoheadrightarrow R_r$（$X\mapsto X$）。 -/
def windowProj (r : ℕ) : windowRing (r + 1) →+* windowRing r :=
  AdjoinRoot.lift (f := (X : (ZMod 3)[X]) ^ (r + 1))
    (algebraMap (ZMod 3) (windowRing r)) (windowMk r X)
    (by
      rw [eval₂_pow, eval₂_X]
      show (windowMk r X) ^ (r + 1) = 0
      rw [← map_pow (windowMk r)]
      exact windowMk_X_pow_eq_zero (Nat.le_add_right r 1))

/-- 投影在多项式像上的作用。 -/
theorem windowProj_mk (r : ℕ) (p : (ZMod 3)[X]) :
    windowProj r (AdjoinRoot.mk ((X : (ZMod 3)[X]) ^ (r + 1)) p) = windowMk r p := by
  unfold windowProj
  rw [AdjoinRoot.lift_mk, ← Polynomial.aeval_def,
    show aeval (windowMk r X) p = aeval (AdjoinRoot.root ((X : (ZMod 3)[X]) ^ r)) p from rfl,
    AdjoinRoot.aeval_eq]
  rfl

/-- 投影在多项式像上的作用：$\pi(\operatorname{mk}_{r+1}p)=\operatorname{mk}_rp$。 -/
theorem windowProj_windowMk (r : ℕ) (p : (ZMod 3)[X]) :
    windowProj r (windowMk (r + 1) p) = windowMk r p :=
  windowProj_mk r p

/-- 投影是满射。 -/
theorem windowProj_surjective (r : ℕ) : Function.Surjective (windowProj r) := by
  intro a
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective a
  exact ⟨windowMk (r + 1) p, by
    unfold windowMk
    rw [windowProj_mk]
    exact hp⟩

/-- $R_r$（$r\ge1$）非平凡：代入 $X=0$ 给出到 $\mathbb F_3$ 的环同态。 -/
private theorem windowRing_nontrivial {r : ℕ} (hr : 0 < r) :
    Nontrivial (windowRing r) := by
  classical
  let e : windowRing r →+* ZMod 3 :=
    AdjoinRoot.lift (f := (X : (ZMod 3)[X]) ^ r)
      (algebraMap (ZMod 3) (ZMod 3)) (0 : ZMod 3)
      (by rw [eval₂_pow, eval₂_X, zero_pow (by omega : r ≠ 0)])
  exact ⟨0, 1, fun h => absurd (congrArg e h) (by
    rw [map_zero, map_one]; decide)⟩

/-- $X$ 在 $R_r$（$r\ge1$）中不是单位。 -/
private theorem not_isUnit_windowMk_X {r : ℕ} (hr : 0 < r) :
    ¬IsUnit (windowMk r X) := by
  haveI : Nontrivial (windowRing r) := windowRing_nontrivial hr
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hz : (windowMk r X) ^ r = 0 := by
    rw [← map_pow (windowMk r), windowMk_X_pow_self]
  have h1 : (1 : windowRing r) = 0 := by
    calc (1 : windowRing r) = (windowMk r X) ^ r * v ^ r := by
          rw [← mul_pow, hv, one_pow]
      _ = 0 := by rw [hz]; ring
  exact zero_ne_one h1.symm

/-- 窗口环单位判据：$\operatorname{mk}_rp$ 可逆当且仅当常数项非零（$r\ge1$）。 -/
theorem isUnit_windowMk_iff {r : ℕ} (hr : 0 < r) {p : (ZMod 3)[X]} :
    IsUnit (windowMk r p) ↔ p.coeff 0 ≠ 0 := by
  constructor
  · intro hu
    by_cases hc : p.coeff 0 = 0
    · refine absurd hu ?_
      obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hc
      rw [map_mul]
      intro hun
      obtain ⟨v, hv⟩ := hun.exists_right_inv
      exact not_isUnit_windowMk_X hr
        (isUnit_iff_exists_inv.mpr
          ⟨windowMk r q * v, by rw [← mul_assoc, hv]⟩)
    · exact hc
  · exact isUnit_mk_X_pow_of_constantCoeff_ne_zero

/-- 沿投影拉回乘法特征（$r\ge1$）。 -/
def mulCharPullback {r : ℕ} (hr : 0 < r) (ψ : MulChar (windowRing r) ℂ) :
    MulChar (windowRing (r + 1)) ℂ where
  toFun := fun a => ψ (windowProj r a)
  map_one' := by show ψ (windowProj r 1) = 1; rw [map_one]; exact map_one ψ
  map_mul' := fun a b => by
    show ψ (windowProj r (a * b)) = ψ (windowProj r a) * ψ (windowProj r b)
    rw [map_mul]
    exact map_mul ψ _ _
  map_nonunit' := fun a ha =>
    MulCharClass.map_nonunit ψ (by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      intro hun
      rw [windowProj_mk] at hun
      rw [isUnit_windowMk_iff hr] at hun
      exact ha (isUnit_windowMk_iff (by omega : 0 < r + 1) |>.mpr hun))

@[simp]
theorem mulCharPullback_apply {r : ℕ} (hr : 0 < r)
    (ψ : MulChar (windowRing r) ℂ) (a : windowRing (r + 1)) :
    mulCharPullback hr ψ a = ψ (windowProj r a) := rfl

/-- 拉回保持 $-1$ 值。 -/
theorem mulCharPullback_neg {r : ℕ} (hr : 0 < r)
    (ψ : MulChar (windowRing r) ℂ) :
    mulCharPullback hr ψ (-1) = ψ (-1) := by
  show ψ (windowProj r (-1)) = ψ (-1)
  rw [map_neg, map_one]

/-- 拉回与取逆交换。 -/
theorem mulCharPullback_inv {r : ℕ} (hr : 0 < r)
    (ψ : MulChar (windowRing r) ℂ) :
    (mulCharPullback hr ψ)⁻¹ = mulCharPullback hr ψ⁻¹ := by
  ext a
  rw [MulChar.inv_apply_eq_inv, mulCharPullback_apply,
    mulCharPullback_apply, MulChar.inv_apply_eq_inv]

/-- 拉回在不可约和上的作用：$A_d^{r+1}(\pi^*\psi)=A_d^r(\psi)$。 -/
theorem irredCharSum_pullback {r d : ℕ} (hr : 0 < r)
    (ψ : MulChar (windowRing r) ℂ) :
    irredCharSum (r + 1) d (mulCharPullback hr ψ) = irredCharSum r d ψ := by
  unfold irredCharSum
  apply Finset.sum_congr rfl
  intro p _
  rw [mulCharPullback_apply, windowProj_windowMk]

/-- 拉回单射。 -/
theorem mulCharPullback_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (mulCharPullback hr) := by
  intro ψ₁ ψ₂ h
  ext a
  obtain ⟨b, hb⟩ := windowProj_surjective r a
  have hco : (mulCharPullback hr ψ₁ : windowRing (r + 1) → ℂ) =
      (mulCharPullback hr ψ₂ : windowRing (r + 1) → ℂ) :=
    congrArg (fun χ : MulChar (windowRing (r + 1)) ℂ => (χ : _ → ℂ)) h
  have := congrFun hco b
  rw [mulCharPullback_apply, mulCharPullback_apply, hb] at this
  exact this

/-- **Jacobi 和的消失阶化简**：$F\equiv T^tu$（$u$ 可逆）时
$J_F(\chi,\psi)=(\chi^{-1}\psi)(u)\,J_{T^t}(\chi,\psi)$。 -/
theorem targetJacobiSum_eq_phase_mul {r t : ℕ} (F : (ZMod 3)[X])
    (u : (windowRing r)ˣ)
    (hu : windowMk r F = (u : windowRing r) * windowMk r (X ^ t))
    (χ ψ : MulChar (windowRing r) ℂ) :
    targetJacobiSum r F χ ψ =
      (χ⁻¹ (u : windowRing r) * ψ (u : windowRing r)) *
        targetJacobiSum r (X ^ t) χ ψ := by
  classical
  set c : ℂ := χ⁻¹ (u : windowRing r) * ψ (u : windowRing r) with hcdef
  have hphase : ∀ b : windowRing r,
      χ⁻¹ ((u : windowRing r) * b) *
          ψ (windowMk r F - (u : windowRing r) * b) =
        c * (χ⁻¹ b * ψ (windowMk r (X ^ t) - b)) := by
    intro b
    rw [hcdef, hu]
    have hsub : (u : windowRing r) * windowMk r (X ^ t) -
        (u : windowRing r) * b = (u : windowRing r) * (windowMk r (X ^ t) - b) := by
      ring
    rw [hsub, map_mul χ⁻¹, map_mul ψ]
    ring
  let e : Equiv (windowRing r) (windowRing r) :=
    { toFun := fun b => (u : windowRing r) * b,
      invFun := fun a => (u⁻¹ : (windowRing r)ˣ) * a,
      left_inv := fun b => by
        show (u⁻¹ : (windowRing r)ˣ) * ((u : (windowRing r)ˣ) * b) = b
        rw [← mul_assoc, Units.inv_mul, one_mul],
      right_inv := fun a => by
        show (u : (windowRing r)ˣ) * ((u⁻¹ : (windowRing r)ˣ) * a) = a
        rw [← mul_assoc, Units.mul_inv, one_mul] }
  calc targetJacobiSum r F χ ψ
      = ∑ a : windowRing r, χ⁻¹ a * ψ (windowMk r F - a) := rfl
    _ = ∑ b : windowRing r,
          χ⁻¹ ((u : windowRing r) * b) *
            ψ (windowMk r F - (u : windowRing r) * b) :=
        (Equiv.sum_comp e (fun a => χ⁻¹ a * ψ (windowMk r F - a))).symm
    _ = ∑ b : windowRing r, c * (χ⁻¹ b * ψ (windowMk r (X ^ t) - b)) :=
        Finset.sum_congr rfl (fun b _ => hphase b)
    _ = c * ∑ b : windowRing r, χ⁻¹ b * ψ (windowMk r (X ^ t) - b) := by
        rw [Finset.mul_sum]
    _ = c * targetJacobiSum r (X ^ t) χ ψ := rfl

/-- **相邻层负配对恒等式**：
$\varphi_{r+1}N_{r+1}-\varphi_rN_r$ 等于导子恰为 $T^{r+1}$（不经过 $R_r$）
的特征上的带符号和。 -/
theorem negPairCount_adjacent {r m n : ℕ} (hr : 0 < r) (hm : 1 < m) (hn : 1 < n) :
    ((Fintype.card (windowRing (r + 1))ˣ : ℂ) * negPairCount (r + 1) m n) -
      ((Fintype.card (windowRing r)ˣ : ℂ) * negPairCount r m n) =
      ∑ χ ∈ (Finset.univ : Finset (MulChar (windowRing (r + 1)) ℂ)).filter
          (fun χ => ¬∃ ψ : MulChar (windowRing r) ℂ, χ = mulCharPullback hr ψ),
        χ (-1) * irredCharSum (r + 1) m χ * irredCharSum (r + 1) n χ⁻¹ := by
  set S : Finset (MulChar (windowRing (r + 1)) ℂ) := Finset.univ with hSdef
  set P : MulChar (windowRing (r + 1)) ℂ → Prop :=
    fun χ => ∃ ψ : MulChar (windowRing r) ℂ, χ = mulCharPullback hr ψ with hPdef
  have hfull : (Fintype.card (windowRing (r + 1))ˣ : ℂ) *
      negPairCount (r + 1) m n =
      ∑ χ ∈ S, χ (-1) * irredCharSum (r + 1) m χ * irredCharSum (r + 1) n χ⁻¹ := by
    rw [hSdef]
    exact negPairCount_eq_character_sum (r + 1) m n hm hn
  have hsplit : (∑ χ ∈ S, χ (-1) * irredCharSum (r + 1) m χ *
        irredCharSum (r + 1) n χ⁻¹) =
      (∑ χ ∈ S.filter P, χ (-1) * irredCharSum (r + 1) m χ *
          irredCharSum (r + 1) n χ⁻¹) +
        ∑ χ ∈ S.filter (fun χ => ¬∃ ψ : MulChar (windowRing r) ℂ,
          χ = mulCharPullback hr ψ), χ (-1) * irredCharSum (r + 1) m χ *
          irredCharSum (r + 1) n χ⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not S
      (f := fun χ => χ (-1) * irredCharSum (r + 1) m χ *
        irredCharSum (r + 1) n χ⁻¹)
      (fun χ => ∃ ψ : MulChar (windowRing r) ℂ,
        χ = mulCharPullback hr ψ)).symm
  -- 拉回部分 = φ_r N_r
  have hbi : S.filter P = (Finset.univ.image (mulCharPullback hr)) := by
    ext χ
    rw [Finset.mem_filter, Finset.mem_image, hSdef, hPdef]
    constructor
    · rintro ⟨_, ⟨ψ, hψ⟩⟩
      exact ⟨ψ, Finset.mem_univ _, hψ.symm⟩
    · rintro ⟨ψ, _, hψ⟩
      exact ⟨Finset.mem_univ _, ⟨ψ, hψ.symm⟩⟩
  have hpullback : (∑ χ ∈ S.filter P, χ (-1) * irredCharSum (r + 1) m χ *
        irredCharSum (r + 1) n χ⁻¹) =
      ∑ ψ : MulChar (windowRing r) ℂ,
        ψ (-1) * irredCharSum r m ψ * irredCharSum r n ψ⁻¹ := by
    rw [hbi, Finset.sum_image (mulCharPullback_injective hr).injOn]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [mulCharPullback_neg hr, irredCharSum_pullback hr,
      mulCharPullback_inv, irredCharSum_pullback hr]
  rw [hfull, hsplit, hpullback, negPairCount_eq_character_sum r m n hm hn]
  rw [add_sub_cancel_left]

end GoldbachWindow
