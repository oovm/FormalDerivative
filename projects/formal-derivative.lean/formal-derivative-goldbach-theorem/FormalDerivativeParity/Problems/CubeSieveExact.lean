import FormalDerivativeParity.Problems.CubeSieveProduct

/-!
# 立方映射在剩余域上是双射：单模数局部因子的精确形式

`CubeSieveLocal` 只用三次根唯一性给出坏类个数的上界。本模块补上存在性：

* `cube_residue_injective`：模不可约 `L`，映射 `r ↦ r³ %ₘ L` 在 `degreeLT (natDegree L)`
  上单射（两个立方同余推出 `L ∣ r - s`，而次数都小于 `deg L`）；
* `cube_residue_surjective`：有限类型上单射即满射，故该映射是双射；
* `exists_dvd_cube_sub`：于是对任意 `c`，同余 `A³ ≡ c (mod L)` 都有解。
  这是 `F_{3^e}` 上立方映射为双射（因 `3 ∤ 3^e - 1`）的多项式版本；
* `card_bad_cube_eq`：单模数坏类个数恰为 `3 ^ (h - deg L)`，即局部密度精确等于 `3 ^ (-deg L)`。

这样 `CubeSievePair`／`CubeSieveProduct` 的精确计数中“解存在”的前提对 `q = 3` 自动成立。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 模不可约 `L`，`r ↦ r³ %ₘ L` 在 `degreeLT (natDegree L)` 上单射。 -/
theorem cube_residue_injective {L : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L) :
    Function.Injective (fun r : Polynomial.degreeLT (ZMod 3) L.natDegree =>
      (⟨((r : (ZMod 3)[X]) ^ 3) %ₘ L,
        mem_degreeLT.mpr (by
          have h := degree_modByMonic_lt ((r : (ZMod 3)[X]) ^ 3) hL
          rwa [degree_eq_natDegree hL.ne_zero] at h)⟩ :
        Polynomial.degreeLT (ZMod 3) L.natDegree)) := by
  intro r s hrs
  have hmod : ((r : (ZMod 3)[X]) ^ 3) %ₘ L = ((s : (ZMod 3)[X]) ^ 3) %ₘ L :=
    congrArg Subtype.val hrs
  have hdvd : L ∣ ((r : (ZMod 3)[X]) - (s : (ZMod 3)[X])) ^ 3 := by
    have h1 : L ∣ ((s : (ZMod 3)[X]) ^ 3 %ₘ L - (s : (ZMod 3)[X]) ^ 3) :=
      dvd_modByMonic_sub _ _
    have h2 : L ∣ ((r : (ZMod 3)[X]) ^ 3 %ₘ L - (r : (ZMod 3)[X]) ^ 3) :=
      dvd_modByMonic_sub _ _
    have heq : ((r : (ZMod 3)[X]) - (s : (ZMod 3)[X])) ^ 3 =
        -((r : (ZMod 3)[X]) ^ 3 %ₘ L - (r : (ZMod 3)[X]) ^ 3) +
          ((s : (ZMod 3)[X]) ^ 3 %ₘ L - (s : (ZMod 3)[X]) ^ 3) := by
      rw [sub_pow_char, hmod]
      ring
    rw [heq]
    exact dvd_add (dvd_neg.mpr h2) h1
  have hLsub : L ∣ (r : (ZMod 3)[X]) - (s : (ZMod 3)[X]) :=
    (irreducible_iff_prime.mp hirr).dvd_of_dvd_pow hdvd
  have hdeg : ((r : (ZMod 3)[X]) - (s : (ZMod 3)[X])).degree < L.degree := by
    rw [degree_eq_natDegree hL.ne_zero]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (mem_degreeLT.mp r.2) (mem_degreeLT.mp s.2))
  have hzero : (r : (ZMod 3)[X]) - (s : (ZMod 3)[X]) = 0 :=
    eq_zero_of_dvd_of_degree_lt hLsub hdeg
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- 同一映射在有限类型上是满射。 -/
theorem cube_residue_surjective {L : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L) :
    Function.Surjective (fun r : Polynomial.degreeLT (ZMod 3) L.natDegree =>
      (⟨((r : (ZMod 3)[X]) ^ 3) %ₘ L,
        mem_degreeLT.mpr (by
          have h := degree_modByMonic_lt ((r : (ZMod 3)[X]) ^ 3) hL
          rwa [degree_eq_natDegree hL.ne_zero] at h)⟩ :
        Polynomial.degreeLT (ZMod 3) L.natDegree)) :=
  Finite.surjective_of_injective (cube_residue_injective hL hirr)

/-- 模不可约 `L`，任意 `c` 都有立方根：存在 `A` 使 `L ∣ A³ - c`。
（`F_{3^e}` 上 `x ↦ x³` 是双射，因为 `3` 与 `3^e - 1` 互素。） -/
theorem exists_dvd_cube_sub {L : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L)
    (c : (ZMod 3)[X]) : ∃ A : (ZMod 3)[X], L ∣ A ^ 3 - c := by
  classical
  have hc : (c %ₘ L).degree < ((L.natDegree : ℕ) : WithBot ℕ) := by
    have h := degree_modByMonic_lt c hL
    rwa [degree_eq_natDegree hL.ne_zero] at h
  obtain ⟨r, hr⟩ := cube_residue_surjective hL hirr ⟨c %ₘ L, mem_degreeLT.mpr hc⟩
  refine ⟨(r : (ZMod 3)[X]), ?_⟩
  have hmod : ((r : (ZMod 3)[X]) ^ 3) %ₘ L = c %ₘ L := congrArg Subtype.val hr
  have h1 : L ∣ ((r : (ZMod 3)[X]) ^ 3 %ₘ L - (r : (ZMod 3)[X]) ^ 3) :=
    dvd_modByMonic_sub _ _
  have h2 : L ∣ c %ₘ L - c := dvd_modByMonic_sub _ _
  have heq : (r : (ZMod 3)[X]) ^ 3 - c =
      -((r : (ZMod 3)[X]) ^ 3 %ₘ L - (r : (ZMod 3)[X]) ^ 3) + (c %ₘ L - c) := by
    rw [hmod]
    ring
  rw [heq]
  exact dvd_add (dvd_neg.mpr h1) h2

/-- 单模数局部因子的精确值：坏类个数恰为 `3 ^ (h - deg L)`。 -/
theorem card_bad_cube_eq {L c : (ZMod 3)[X]} (hL : L.Monic) (hirr : Irreducible L)
    {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c}
      = 3 ^ (h - e) := by
  classical
  -- 存在一个次数 `< h` 的解：把任意解模 `L` 约化
  obtain ⟨A₁, hA₁⟩ := exists_dvd_cube_sub hL hirr c
  have hA₀deg : (A₁ %ₘ L).degree < ((h : ℕ) : WithBot ℕ) := by
    have h1 := degree_modByMonic_lt A₁ hL
    rw [degree_eq_natDegree hL.ne_zero, he] at h1
    exact lt_of_lt_of_le h1 (by exact_mod_cast heh)
  let A₀ : Polynomial.degreeLT (ZMod 3) h := ⟨A₁ %ₘ L, mem_degreeLT.mpr hA₀deg⟩
  have hA₀ : L ∣ (A₀ : (ZMod 3)[X]) ^ 3 - c := by
    have h1 : L ∣ (A₀ : (ZMod 3)[X]) - A₁ := dvd_modByMonic_sub A₁ L
    have h2 : L ∣ (A₀ : (ZMod 3)[X]) ^ 3 - A₁ ^ 3 := by
      have h3 : (A₀ : (ZMod 3)[X]) ^ 3 - A₁ ^ 3 = ((A₀ : (ZMod 3)[X]) - A₁) ^ 3 := by
        rw [sub_pow_char]
      rw [h3]
      exact dvd_pow h1 (by norm_num)
    have h4 : L ∣ (A₀ : (ZMod 3)[X]) ^ 3 - A₁ ^ 3 + (A₁ ^ 3 - c) := dvd_add h2 hA₁
    convert h4 using 1
    ring
  -- 解集是一个模 `L` 的陪集
  have hsub : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c}, L ∣ (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) :=
    fun A => dvd_sub_of_cube_sub_dvd hirr A.2 hA₀
  have hdecomp : ∀ A : {A : Polynomial.degreeLT (ZMod 3) h //
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c},
      L * (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L) =
        (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
    intro A
    have hmod : ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) %ₘ L = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr (hsub A)
    have h' := ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])).modByMonic_add_div L
    rw [hmod, zero_add] at h'
    exact h'
  let f : {A : Polynomial.degreeLT (ZMod 3) h //
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c} → Polynomial.degreeLT (ZMod 3) (h - e) :=
    fun A => ⟨((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L,
      mem_degreeLT.mpr (natDegree_divByMonic_lt hL he heh
        (mem_degreeLT.mp A.1.2) (mem_degreeLT.mp A₀.2) (hsub A))⟩
  have hmem : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - e),
      ((A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X])).degree < ((h : ℕ) : WithBot ℕ) := by
    intro Q
    rcases eq_or_ne (Q : (ZMod 3)[X]) 0 with hQ | hQ
    · rw [hQ, mul_zero, add_zero]
      exact mem_degreeLT.mp A₀.2
    · have hQlt : (Q : (ZMod 3)[X]).natDegree < h - e := by
        have h := mem_degreeLT.mp Q.2
        rw [degree_eq_natDegree hQ] at h
        exact_mod_cast h
      have hMQ : (L * (Q : (ZMod 3)[X])).natDegree < h := by
        rw [hL.natDegree_mul' hQ, he]
        omega
      have h2 : (L * (Q : (ZMod 3)[X])).degree < ((h : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hL.ne_zero hQ)]
        exact_mod_cast hMQ
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (mem_degreeLT.mp A₀.2) h2)
  have hcond : ∀ Q : Polynomial.degreeLT (ZMod 3) (h - e),
      L ∣ ((A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X])) ^ 3 - c := by
    intro Q
    have hcube : ((A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X])) ^ 3 =
        (A₀ : (ZMod 3)[X]) ^ 3 + (L * (Q : (ZMod 3)[X])) ^ 3 := by
      rw [add_pow_char]
    have hdvd : L ∣ (L * (Q : (ZMod 3)[X])) ^ 3 :=
      dvd_pow (dvd_mul_right L (Q : (ZMod 3)[X])) (by norm_num)
    have heq : ((A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X])) ^ 3 - c =
        (L * (Q : (ZMod 3)[X])) ^ 3 + ((A₀ : (ZMod 3)[X]) ^ 3 - c) := by
      rw [hcube]
      ring
    rw [heq]
    exact dvd_add hdvd hA₀
  let g : Polynomial.degreeLT (ZMod 3) (h - e) →
      {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c} :=
    fun Q => ⟨⟨(A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X]), mem_degreeLT.mpr (hmem Q)⟩,
      hcond Q⟩
  have hgf : ∀ Q, f (g Q) = Q := by
    intro Q
    apply Subtype.ext
    show ((A₀ : (ZMod 3)[X]) + L * (Q : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L =
      (Q : (ZMod 3)[X])
    rw [add_sub_cancel_left, Polynomial.mul_divByMonic_cancel_left (Q : (ZMod 3)[X]) hL]
  have hfg : ∀ A, g (f A) = A := by
    intro A
    apply Subtype.ext
    apply Subtype.ext
    show (A₀ : (ZMod 3)[X]) + L * (((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L) =
      (A.1 : (ZMod 3)[X])
    rw [hdecomp A]
    ring
  have hcard : Nat.card {A : Polynomial.degreeLT (ZMod 3) h //
      L ∣ (A : (ZMod 3)[X]) ^ 3 - c} = Nat.card (Polynomial.degreeLT (ZMod 3) (h - e)) :=
    Nat.card_congr { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
  rw [hcard, Nat.card_eq_fintype_card, card_degreeLT]

-- 公理审计
#print axioms cube_residue_injective
#print axioms cube_residue_surjective
#print axioms exists_dvd_cube_sub
#print axioms card_bad_cube_eq

end FormalDerivativeParity
