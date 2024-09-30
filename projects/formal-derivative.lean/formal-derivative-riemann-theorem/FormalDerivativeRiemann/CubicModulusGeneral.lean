import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# 任意域上的首一三次模抵消

本文件把 `CubicModulus` 从 `𝔽₃` 提升到任意域 `K`，供 `𝔽₅` 及其它有限域复用。

* `monicOfG`、`lowPartG`、`monicDegMG = M·g + r` 的参数化；
* `monicDegMG_injective`、`monicDegMG_surjective`：恰好取遍全体 `n ≥ 3` 次首一多项式；
* `chiOfMG`：由余类特征诱导的多项式特征；
* `sum_chi_monicDegMG`：余类特征和为零则每阶 `n ≥ 3` 的特征和为零。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

variable {K : Type*} [Field K]

/-! ## 首一多项式系数参数化 -/

/-- 首一 `n` 次多项式：`X^n + ∑_{i<n} a_i X^i`。 -/
noncomputable def monicOfG (n : ℕ) (a : Fin n → K) : K[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- `monicOfG` 的低阶部分求和公式。 -/
theorem coeff_sum_monicOfG (n : ℕ) (a : Fin n → K) (k : ℕ) :
    (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).coeff k =
      if h : k < n then a ⟨k, h⟩ else 0 := by
  classical
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge k n with hlt | hge
  · rw [dif_pos hlt]
    have key : ∀ i : Fin n, (if k = (i : ℕ) then a i else (0 : K))
        = (if i = ⟨k, hlt⟩ then a ⟨k, hlt⟩ else 0) := by
      intro i
      rcases Decidable.em ((i : ℕ) = k) with he | he
      · have hi : i = ⟨k, hlt⟩ := Fin.ext he
        subst hi
        simp
      · rw [if_neg (fun hh => he hh.symm),
          if_neg (fun hh => he (congrArg Fin.val hh))]
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    rw [Finset.sum_ite_eq']
    simp
  · rw [dif_neg (by omega : ¬(k < n))]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [if_neg]
    intro he
    omega

/-- `monicOfG` 的系数。 -/
theorem coeff_monicOfG (n : ℕ) (a : Fin n → K) (k : ℕ) :
    (monicOfG n a).coeff k =
      if h : k = n then 1
      else if h' : k < n then a ⟨k, h'⟩
      else 0 := by
  unfold monicOfG
  rw [coeff_add, coeff_sum_monicOfG, coeff_X_pow]
  rcases Nat.lt_trichotomy k n with hlt | heq | hgt
  · rw [if_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k = n)), dif_pos hlt]
    simp
  · rw [if_pos heq, dif_neg (by omega : ¬(k < n)), dif_pos heq]
    simp
  · rw [if_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k = n)),
      dif_neg (by omega : ¬(k < n))]
    simp

/-- `monicOfG n a` 的次数为 `n`。 -/
theorem natDegree_monicOfG (n : ℕ) (a : Fin n → K) :
    (monicOfG n a).natDegree = n := by
  have hc : (monicOfG n a).coeff n = 1 := by
    rw [coeff_monicOfG]
    simp
  have hle : n ≤ (monicOfG n a).natDegree :=
    le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
  have hge : (monicOfG n a).natDegree ≤ n := by
    unfold monicOfG
    have h1 : (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree ≤ n := by
      calc _ ≤ Finset.sup Finset.univ (fun i : Fin n => (C (a i) * X ^ (i : ℕ)).natDegree) :=
            natDegree_sum_le _ _
        _ ≤ n := Finset.sup_le fun i _ => by
            have := natDegree_C_mul_X_pow_le (a i) (i : ℕ)
            omega
    calc (X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree
        ≤ max (natDegree (X ^ n)) ((∑ i : Fin n, C (a i) * X ^ (i : ℕ)).natDegree) :=
          natDegree_add_le _ _
      _ ≤ n := by
          rw [Nat.max_le, natDegree_X_pow]
          exact ⟨le_refl n, h1⟩
  exact Nat.le_antisymm hge hle

/-- `monicOfG n a` 首一。 -/
theorem monic_monicOfG (n : ℕ) (a : Fin n → K) : Monic (monicOfG n a) := by
  show (monicOfG n a).coeff (monicOfG n a).natDegree = 1
  rw [natDegree_monicOfG n a, coeff_monicOfG]
  simp

/-- 首一 `n` 次多项式由其低阶系数唯一决定。 -/
theorem eq_monicOfG (p : K[X]) (n : ℕ) (hp : Monic p) (hn : p.natDegree = n) :
    p = monicOfG n (fun i => p.coeff i) := by
  ext k
  rw [coeff_monicOfG]
  rcases Nat.lt_trichotomy k n with hlt | heq | hgt
  · rw [dif_neg (by omega : ¬(k = n)), dif_pos hlt]
  · rw [dif_pos heq]
    subst heq
    rw [← hn]
    exact coeff_natDegree.trans hp
  · rw [dif_neg (by omega : ¬(k = n)), dif_neg (by omega : ¬(k < n))]
    exact coeff_eq_zero_of_natDegree_lt (by omega : k > p.natDegree)

/-- 系数相同的首一多项式相等。 -/
theorem monicOfG_injective (n : ℕ) : Function.Injective (monicOfG (K := K) n) := by
  intro a b hab
  refine funext fun i => ?_
  have := congrArg (fun p : K[X] => p.coeff (i : ℕ)) hab
  rw [coeff_monicOfG, coeff_monicOfG] at this
  rw [dif_neg (by omega : (i : ℕ) ≠ n), dif_neg (by omega : (i : ℕ) ≠ n)] at this
  rw [dif_pos i.is_lt, dif_pos i.is_lt] at this
  simpa using this

/-- 低阶部分：`p 0 + p 1 · X + p 2 · X²`。 -/
noncomputable def lowPartG (p : Fin 3 → K) : K[X] :=
  C (p 0) + C (p 1) * X + C (p 2) * X ^ 2

theorem coeff_lowPartG (p : Fin 3 → K) (i : Fin 3) :
    (lowPartG p).coeff (i : ℕ) = p i := by
  fin_cases i <;> simp [lowPartG]

/-- 低阶部分次数不超过 `2`。 -/
theorem natDegree_lowPart_leG (p : Fin 3 → K) : (lowPartG p).natDegree ≤ 2 := by
  unfold lowPartG
  have hc : ∀ a : K, ∀ k : ℕ, (C a * X ^ k).natDegree ≤ k := fun a k =>
    calc (C a * X ^ k).natDegree ≤ (C a).natDegree + (X ^ k).natDegree := natDegree_mul_le
      _ ≤ 0 + k := by
          gcongr
          · exact (natDegree_C a).le
          · rw [natDegree_X_pow]
      _ ≤ k := Nat.le_of_eq (Nat.zero_add k)
  calc (C (p 0) + C (p 1) * X + C (p 2) * X ^ 2).natDegree
      ≤ max ((C (p 0) + C (p 1) * X).natDegree) ((C (p 2) * X ^ 2).natDegree) :=
        natDegree_add_le _ _
    _ ≤ max 1 2 := by
        gcongr
        · calc (C (p 0) + C (p 1) * X).natDegree
              ≤ max ((C (p 0)).natDegree) ((C (p 1) * X).natDegree) := natDegree_add_le _ _
            _ ≤ max 0 1 := by
                gcongr
                · exact (natDegree_C (p 0)).le
                · simpa using hc (p 1) 1
        · exact hc (p 2) 2
    _ ≤ 2 := by simp

/-! ## `M · g + r` 参数化 -/

/-- 高阶部分：`M · g`。 -/
noncomputable def highPartMG (M : K[X]) (n : ℕ) (b : Fin (n - 3) → K) : K[X] :=
  M * monicOfG (n - 3) b

/-- 参数化：`M · g + r`。 -/
noncomputable def monicDegMG (M : K[X]) (n : ℕ) (b : Fin (n - 3) → K)
    (p : Fin 3 → K) : K[X] :=
  highPartMG M n b + lowPartG p

theorem natDegree_highPartMG {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → K) :
    (highPartMG M n b).natDegree = n := by
  unfold highPartMG
  rw [Monic.natDegree_mul hM (monic_monicOfG (n - 3) b), hdeg, natDegree_monicOfG]
  omega

theorem monic_highPartMG {M : K[X]} (hM : Monic M) (n : ℕ)
    (b : Fin (n - 3) → K) : Monic (highPartMG M n b) :=
  Monic.mul hM (monic_monicOfG (n - 3) b)

theorem natDegree_monicDegMG {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → K) (p : Fin 3 → K) :
    (monicDegMG M n b p).natDegree = n := by
  unfold monicDegMG
  have hlt : (lowPartG p).natDegree < (highPartMG M n b).natDegree := by
    rw [natDegree_highPartMG hM hdeg n hn b]
    have := natDegree_lowPart_leG p
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_highPartMG hM hdeg n hn b]

theorem monic_monicDegMG {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) (b : Fin (n - 3) → K) (p : Fin 3 → K) :
    Monic (monicDegMG M n b p) := by
  show (monicDegMG M n b p).coeff (monicDegMG M n b p).natDegree = 1
  rw [natDegree_monicDegMG hM hdeg n hn b p]
  unfold monicDegMG
  rw [coeff_add]
  have hlow : (lowPartG p).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by
      have h := natDegree_lowPart_leG p
      omega)
  have hhigh : (highPartMG M n b).coeff n = 1 := by
    have hnd := natDegree_highPartMG hM hdeg n hn b
    have h2 := coeff_natDegree (p := highPartMG M n b)
    rw [hnd] at h2
    rw [h2]
    exact monic_highPartMG hM n b
  rw [hlow, hhigh]
  simp

theorem modByMonic_monicDegMG {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (b : Fin (n - 3) → K) (p : Fin 3 → K) :
    (monicDegMG M n b p) %ₘ M = lowPartG p := by
  unfold monicDegMG
  refine (div_modByMonic_unique (monicOfG (n - 3) b) (lowPartG p) hM
    ⟨add_comm _ _, ?_⟩).2
  calc degree (lowPartG p) ≤ (lowPartG p).natDegree := degree_le_natDegree
    _ < 3 := by
        have hlt : (lowPartG p).natDegree < 3 := by
          have := natDegree_lowPart_leG p
          omega
        exact_mod_cast hlt
    _ = degree M := by
        rw [degree_eq_natDegree hM.ne_zero, hdeg]
        rfl

theorem monicDegMG_injective {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective
      (fun x : (Fin (n - 3) → K) × (Fin 3 → K) => monicDegMG M n x.1 x.2) := by
  intro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hxy
  have hmod : lowPartG p₁ = lowPartG p₂ := by
    have h1 := congrArg (fun f : K[X] => f %ₘ M) hxy
    rw [modByMonic_monicDegMG hM hdeg, modByMonic_monicDegMG hM hdeg] at h1
    exact h1
  have hp : p₁ = p₂ := by
    refine funext fun i => ?_
    fin_cases i
    · simpa [lowPartG] using congrArg (fun f : K[X] => f.coeff 0) hmod
    · simpa [lowPartG] using congrArg (fun f : K[X] => f.coeff 1) hmod
    · simpa [lowPartG] using congrArg (fun f : K[X] => f.coeff 2) hmod
  have hg : highPartMG M n b₁ = highPartMG M n b₂ := by
    have h1 : monicDegMG M n b₁ p₂ = monicDegMG M n b₂ p₂ := by
      rw [← hp] at hxy ⊢
      exact hxy
    have h2 := congrArg (fun f : K[X] => f - lowPartG p₂) h1
    have h3 : monicDegMG M n b₁ p₂ - lowPartG p₂ = highPartMG M n b₁ := by
      unfold monicDegMG
      exact add_sub_cancel_right (highPartMG M n b₁) (lowPartG p₂)
    have h4 : monicDegMG M n b₂ p₂ - lowPartG p₂ = highPartMG M n b₂ := by
      unfold monicDegMG
      exact add_sub_cancel_right (highPartMG M n b₂) (lowPartG p₂)
    rw [← h3, ← h4]
    exact h2
  have hb : b₁ = b₂ := by
    unfold highPartMG at hg
    have h4 : M * (monicOfG (n - 3) b₁ - monicOfG (n - 3) b₂) = 0 := by
      rw [mul_sub, hg, sub_self]
    have h5 := (mul_eq_zero.mp h4).resolve_left hM.ne_zero
    exact monicOfG_injective (n - 3) (sub_eq_zero.mp h5)
  exact Prod.ext hb hp

theorem monicDegMG_surjective {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (n : ℕ) (hn : 3 ≤ n) :
    ∀ f : K[X], Monic f → f.natDegree = n →
      ∃ x : (Fin (n - 3) → K) × (Fin 3 → K), f = monicDegMG M n x.1 x.2 := by
  intro f hf hfdeg
  set g := f /ₘ M with hg_def
  set r := f %ₘ M with hr_def
  have hgn : g.natDegree = n - 3 := by
    have h := natDegree_divByMonic f hM
    rw [hfdeg, hdeg] at h
    rw [hg_def]
    exact h
  have hgm : Monic g := by
    rw [hg_def, Polynomial.Monic]
    rw [leadingCoeff_divByMonic_of_monic hM]
    · exact hf
    · rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hf.ne_zero]
      rw [hdeg, hfdeg]
      exact_mod_cast hn
  have hrd : r.natDegree ≤ 2 := by
    rw [hr_def]
    have h1 := degree_modByMonic_lt f hM
    rw [degree_eq_natDegree hM.ne_zero, hdeg] at h1
    by_cases h2 : f %ₘ M = 0
    · rw [h2]
      simp
    · rw [degree_eq_natDegree h2] at h1
      norm_cast at h1
      omega
  have hg_eq : g = monicOfG (n - 3) (fun i => g.coeff i) := eq_monicOfG g (n - 3) hgm hgn
  have hr_eq : r = lowPartG (fun j => r.coeff j) := by
    unfold lowPartG
    ext k
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      rcases k with (_ | _ | _ | k)
      · simp
      · simp
      · simp
      · exfalso
        omega
    · have h1 : r.coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega : k > r.natDegree)
      rw [h1, coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
      simp only [if_neg (by omega : ¬(k = 0)), if_neg (by omega : ¬(k = 1)),
        if_neg (by omega : ¬(k = 2))]
      simp
  refine ⟨(fun i => g.coeff i, fun j => r.coeff j), ?_⟩
  calc f = r + M * g := by
        rw [hr_def, hg_def]
        exact (modByMonic_add_div f M).symm
    _ = lowPartG (fun j => r.coeff j) + M * monicOfG (n - 3) (fun i => g.coeff i) := by
        rw [← hr_eq, ← hg_eq]
    _ = monicDegMG M n (fun i => g.coeff i) (fun j => r.coeff j) := by
        unfold monicDegMG highPartMG
        rw [add_comm]

/-! ## 特征与整体抵消 -/

/-- 由余类特征 `χA` 诱导的多项式特征。 -/
noncomputable def chiOfMG (M : K[X]) (χA : (Fin 3 → K) → ℂ) : K[X] → ℂ :=
  fun f => χA (fun i => (f %ₘ M).coeff i)

theorem chiOfMG_monicDegMG {M : K[X]} (hM : Monic M) (hdeg : M.natDegree = 3)
    (χA : (Fin 3 → K) → ℂ) (n : ℕ) (hn : 3 ≤ n)
    (b : Fin (n - 3) → K) (p : Fin 3 → K) :
    chiOfMG M χA (monicDegMG M n b p) = χA p := by
  unfold chiOfMG
  have hfun : (fun i : Fin 3 => (monicDegMG M n b p %ₘ M).coeff i) = p := by
    funext i
    rw [modByMonic_monicDegMG hM hdeg, coeff_lowPartG]
  rw [hfun]

/-- 用 `monicOfG` 与 `monicDegMG` 两种参数化求和相同。 -/
theorem sum_monicOfG_eq_sum_monicDegG [Fintype K] {M : K[X]} (hM : Monic M)
    (hdeg : M.natDegree = 3) (n : ℕ) (hn : 3 ≤ n) (F : K[X] → ℂ) :
    ∑ a : Fin n → K, F (monicOfG n a) =
      ∑ x : (Fin (n - 3) → K) × (Fin 3 → K), F (monicDegMG M n x.1 x.2) := by
  classical
  have hA : (Finset.univ.image (monicOfG (K := K) n) : Finset K[X]) =
      Finset.univ.image (fun x : (Fin (n - 3) → K) × (Fin 3 → K) =>
        monicDegMG M n x.1 x.2) := by
    apply Finset.ext
    intro f
    constructor
    · intro hf
      rcases Finset.mem_image.mp hf with ⟨a, _, rfl⟩
      rcases monicDegMG_surjective hM hdeg n hn (monicOfG n a) (monic_monicOfG n a)
        (natDegree_monicOfG n a) with ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩
    · intro hf
      rcases Finset.mem_image.mp hf with ⟨x, _, rfl⟩
      have hx := eq_monicOfG (monicDegMG M n x.1 x.2) n
        (monic_monicDegMG hM hdeg n hn x.1 x.2)
        (natDegree_monicDegMG hM hdeg n hn x.1 x.2)
      exact Finset.mem_image.mpr
        ⟨fun i => (monicDegMG M n x.1 x.2).coeff i, Finset.mem_univ _, hx.symm⟩
  have h1 : (∑ f ∈ Finset.univ.image (monicOfG (K := K) n), F f) =
      ∑ a : Fin n → K, F (monicOfG n a) :=
    Finset.sum_image (s := Finset.univ) (g := monicOfG (K := K) n) (f := F)
      (fun a _ b _ h => monicOfG_injective n h)
  have h2 : (∑ f ∈ Finset.univ.image
        (fun x : (Fin (n - 3) → K) × (Fin 3 → K) =>
          monicDegMG M n x.1 x.2), F f) =
      ∑ x : (Fin (n - 3) → K) × (Fin 3 → K),
        F (monicDegMG M n x.1 x.2) :=
    Finset.sum_image (s := Finset.univ)
      (g := fun x : (Fin (n - 3) → K) × (Fin 3 → K) =>
        monicDegMG M n x.1 x.2) (f := F)
      (fun x _ y _ h => monicDegMG_injective hM hdeg n hn h)
  rw [← h1, hA, h2]

/-- 余类特征和为零，则每阶 `n ≥ 3` 的首一多项式特征和为零。 -/
theorem sum_chi_monicDegMG [Fintype K] {M : K[X]} (hM : Monic M)
    (hdeg : M.natDegree = 3) (χA : (Fin 3 → K) → ℂ)
    (hS : ∑ p : Fin 3 → K, χA p = 0) (n : ℕ) (hn : 3 ≤ n) :
    ∑ x : (Fin (n - 3) → K) × (Fin 3 → K),
      chiOfMG M χA (monicDegMG M n x.1 x.2) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ b : Fin (n - 3) → K,
      (∑ p : Fin 3 → K, chiOfMG M χA (monicDegMG M n b p)) = 0 := by
    intro b
    rw [Finset.sum_congr rfl (fun p _ => chiOfMG_monicDegMG hM hdeg χA n hn b p)]
    exact hS
  exact Finset.sum_eq_zero (fun b _ => h b)

end FormalDerivativeRiemann
