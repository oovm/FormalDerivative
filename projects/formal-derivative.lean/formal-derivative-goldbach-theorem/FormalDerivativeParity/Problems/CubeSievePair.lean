import FormalDerivativeParity.Problems.CubeSieveMulti

/-!
# 筛法的配对局部因子：互素模数的乘积

`CubeSieveLocal` 给出单个模数的坏类上界，`CubeSieveMulti` 把它拼成有限并集。
本模块证明**两个互素模数**的乘积局部因子：条件 `L₁ ∣ A³ - c₁` 与 `L₂ ∣ A³ - c₂`
在 `deg A < h` 的样本里恰好占一个模 `L₁ * L₂` 的陪集，因此（解存在时）

`# {A : deg A < h | L₁ ∣ A³ - c₁ ∧ L₂ ∣ A³ - c₂} = 3 ^ (h - e₁ - e₂)`，

其中 `eᵢ = deg Lᵢ`；解不存在时左端为零。于是无条件地有上界
`≤ 3 ^ (h - e₁ - e₂)`。

证明分三步：三次根唯一性把两个条件分别压成 `A ≡ A₀ (mod Lᵢ)`；互素性把二者合成
`L₁ * L₂ ∣ A - A₀`；再取 `A ↦ (A - A₀) /ₘ (L₁ * L₂)` 与逆映射
`Q ↦ A₀ + L₁ * L₂ * Q` 构成到 `degreeLT (h - e₁ - e₂)` 的双射。
这就是蓝图 §3 第 1 条要求的“把有限 CRT 计数接到同一组局部因子”：
两个互素模数的局部因子相乘。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 配对局部因子的精确计数：两个互素模数的联合坏类是一个模 `L₁ * L₂` 的陪集。 -/
theorem card_bad_cube_pair_eq {L₁ L₂ c₁ c₂ : (ZMod 3)[X]} (h₁ : L₁.Monic)
    (hirr₁ : Irreducible L₁) (h₂ : L₂.Monic) (hirr₂ : Irreducible L₂) (hneL : L₁ ≠ L₂)
    {e₁ e₂ h : ℕ} (he₁ : L₁.natDegree = e₁) (he₂ : L₂.natDegree = e₂)
    (hsum : e₁ + e₂ ≤ h)
    (hne : ∃ A : Polynomial.degreeLT (ZMod 3) h,
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      = 3 ^ (h - (e₁ + e₂)) := by
  classical
  obtain ⟨A₀, hA₀⟩ := hne
  have hMmono : (L₁ * L₂).Monic := h₁.mul h₂
  have hMdeg : (L₁ * L₂).natDegree = e₁ + e₂ := by
    rw [h₁.natDegree_mul h₂, he₁, he₂]
  -- 两个不同的首一不可约多项式互素
  have hcop : IsCoprime L₁ L₂ := by
    rw [hirr₁.coprime_iff_not_dvd]
    intro hdvd
    exact hneL (eq_of_monic_of_associated h₁ h₂ (hirr₁.associated_of_dvd hirr₂ hdvd))
  -- 解集里每个 `A` 都与 `A₀` 模 `L₁ * L₂` 同余
  have hsub : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂},
      L₁ * L₂ ∣ (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
    intro A
    exact hcop.mul_dvd (dvd_sub_of_cube_sub_dvd hirr₁ A.2.1 hA₀.1)
      (dvd_sub_of_cube_sub_dvd hirr₂ A.2.2 hA₀.2)
  have hdecomp : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂},
      L₁ * L₂ * (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ (L₁ * L₂)) =
        (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
    intro A
    have hmod : ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) %ₘ (L₁ * L₂) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hMmono).mpr (hsub A)
    have h' := ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])).modByMonic_add_div (L₁ * L₂)
    rw [hmod, zero_add] at h'
    exact h'
  -- 解集到 `deg < h - e₁ - e₂` 的映射
  let f : {A : Polynomial.degreeLT (ZMod 3) h //
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} →
      Polynomial.degreeLT (ZMod 3) (h - (e₁ + e₂)) :=
    fun A => ⟨((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ (L₁ * L₂),
      mem_degreeLT.mpr (natDegree_divByMonic_lt hMmono hMdeg hsum
        (mem_degreeLT.mp A.1.2) (mem_degreeLT.mp A₀.2) (hsub A))⟩
  -- 逆映射：`Q ↦ A₀ + L₁ * L₂ * Q`
  have hmem : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - (e₁ + e₂)),
      ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])).degree < ((h : ℕ) : WithBot ℕ) := by
    intro Q
    rcases eq_or_ne (Q : (ZMod 3)[X]) 0 with hQ | hQ
    · rw [hQ, mul_zero, add_zero]
      exact mem_degreeLT.mp A₀.2
    · have hQlt : (Q : (ZMod 3)[X]).natDegree < h - (e₁ + e₂) := by
        have h := mem_degreeLT.mp Q.2
        rw [degree_eq_natDegree hQ] at h
        exact_mod_cast h
      have hMQ : (L₁ * L₂ * (Q : (ZMod 3)[X])).natDegree < h := by
        rw [hMmono.natDegree_mul' hQ, hMdeg]
        omega
      have h2 : (L₁ * L₂ * (Q : (ZMod 3)[X])).degree < ((h : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hMmono.ne_zero hQ)]
        exact_mod_cast hMQ
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (mem_degreeLT.mp A₀.2) h2)
  have hcond : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - (e₁ + e₂)),
      L₁ ∣ ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 - c₁ ∧
      L₂ ∣ ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 - c₂ := by
    intro Q
    have hcube : ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 =
        (A₀ : (ZMod 3)[X]) ^ 3 + (L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 := by
      rw [add_pow_char]
    constructor
    · have hdvd : L₁ ∣ (L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 :=
        dvd_pow ((dvd_mul_right L₁ L₂).mul_right (Q : (ZMod 3)[X])) (by norm_num)
      have heq : ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 - c₁ =
          (L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 + ((A₀ : (ZMod 3)[X]) ^ 3 - c₁) := by
        rw [hcube]
        ring
      rw [heq]
      exact dvd_add hdvd hA₀.1
    · have hdvd : L₂ ∣ (L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 :=
        dvd_pow ((dvd_mul_left L₂ L₁).mul_right (Q : (ZMod 3)[X])) (by norm_num)
      have heq : ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 - c₂ =
          (L₁ * L₂ * (Q : (ZMod 3)[X])) ^ 3 + ((A₀ : (ZMod 3)[X]) ^ 3 - c₂) := by
        rw [hcube]
        ring
      rw [heq]
      exact dvd_add hdvd hA₀.2
  let g : Polynomial.degreeLT (ZMod 3) (h - (e₁ + e₂)) →
      {A : Polynomial.degreeLT (ZMod 3) h //
        L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} :=
    fun Q => ⟨⟨(A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X]), mem_degreeLT.mpr (hmem Q)⟩,
      hcond Q⟩
  have hgf : ∀ Q, f (g Q) = Q := by
    intro Q
    apply Subtype.ext
    show ((A₀ : (ZMod 3)[X]) + L₁ * L₂ * (Q : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ
       (L₁ * L₂) = (Q : (ZMod 3)[X])
    rw [add_sub_cancel_left, Polynomial.mul_divByMonic_cancel_left (Q : (ZMod 3)[X]) hMmono]
  have hfg : ∀ A, g (f A) = A := by
    intro A
    apply Subtype.ext
    apply Subtype.ext
    show (A₀ : (ZMod 3)[X]) + L₁ * L₂ * (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ
       (L₁ * L₂)) = (A.1 : (ZMod 3)[X])
    rw [hdecomp A]
    ring
  have hcard : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      = Nat.card (Polynomial.degreeLT (ZMod 3) (h - (e₁ + e₂))) :=
    Nat.card_congr
      { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
  rw [hcard, Nat.card_eq_fintype_card, card_degreeLT]

/-- 配对局部因子的无条件上界：不假设解存在时计数为零，否则等于 `3 ^ (h - e₁ - e₂)`。 -/
theorem card_bad_cube_pair_le {L₁ L₂ c₁ c₂ : (ZMod 3)[X]} (h₁ : L₁.Monic)
    (hirr₁ : Irreducible L₁) (h₂ : L₂.Monic) (hirr₂ : Irreducible L₂) (hneL : L₁ ≠ L₂)
    {e₁ e₂ h : ℕ} (he₁ : L₁.natDegree = e₁) (he₂ : L₂.natDegree = e₂)
    (hsum : e₁ + e₂ ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
        L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂}
      ≤ 3 ^ (h - (e₁ + e₂)) := by
  classical
  by_cases hne : ∃ A : Polynomial.degreeLT (ZMod 3) h,
      L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂
  · rw [card_bad_cube_pair_eq h₁ hirr₁ h₂ hirr₂ hneL he₁ he₂ hsum hne]
  · haveI : IsEmpty {A : Polynomial.degreeLT (ZMod 3) h //
        L₁ ∣ (A : (ZMod 3)[X]) ^ 3 - c₁ ∧ L₂ ∣ (A : (ZMod 3)[X]) ^ 3 - c₂} :=
      ⟨fun A => hne ⟨A.1, A.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

-- 公理审计
#print axioms card_bad_cube_pair_eq
#print axioms card_bad_cube_pair_le

end FormalDerivativeParity
