import FormalDerivativeSchanuel.Positive.KubotaEliminate

namespace FormalDerivativeSchanuel.Kubota

open MvPolynomial

variable {U ι : Type*} [Field U] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- 两个线性系数的比值满足乘子之比对应的差分方程。 -/
theorem ratio_eigen (σ : U ≃+* U) {A c : ι → U} {Q : U}
    (hA : ∀ i, A i ≠ 0) (hc : ∀ i, σ (c i) * A i = Q * c i)
    (j : ι) (hj : c j ≠ 0) (i : ι) :
    σ (c i / c j) = (A j / A i) * (c i / c j) := by
  have hs : σ (c j) ≠ 0 := (map_ne_zero σ).mpr hj
  rw [map_div₀]
  field_simp [hs, hA i, hj]
  linear_combination c j * hc i - c i * hc j

/-- 已归一化为线性形式的特征多项式可直接得到固定系数关系，不要求 `U` 完美。 -/
theorem fixed_relation_of_linear_eigen
    (σ : U ≃+* U) (a q u : U) (B c : ι → U)
    (ha : a ≠ 0) (j : ι) (hj : c j ≠ 0)
    (he : IsEigenWith σ (fun _ => a) B q
      ((∑ i, C (c i) * X i) + C u)) :
    ∃ (d : ι → U) (u' : U), d j = 1 ∧ (∀ i, σ (d i) = d i) ∧
      a * u' = σ u' + (∑ i, d i * B i) := by
  classical
  have hne (i : ι) : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h
    have h1 := congrArg (fun m : ι →₀ ℕ => m i) h
    simp at h1
  have hLc (i : ι) :
      (∑ k, C (c k) * X k : MvPolynomial ι U).coeff (Finsupp.single i 1) = c i := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
    · intro k _ hki
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_neg (by
          intro hEq
          rcases (Finsupp.single_eq_single_iff k i 1 1).mp hEq with ⟨hki', _⟩ | ⟨h1, _⟩
          · exact hki hki'
          · exact absurd h1 one_ne_zero),
        mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hci : ∀ i, σ (c i) * a = q * c i := by
    intro i
    have h := congrArg (fun P : MvPolynomial ι U => P.coeff (Finsupp.single i 1)) he
    rw [twist_add, twist_C, MvPolynomial.coeff_add, coeff_twist_linear_eq,
      MvPolynomial.coeff_C, if_neg (hne i), add_zero,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, hLc,
      MvPolynomial.coeff_C, if_neg (hne i), add_zero] at h
    simpa using h
  let d := fun i => c i / c j
  have hd : ∀ i, σ (d i) = d i := by
    intro i
    by_cases hi : c i = 0
    · simp [d, hi]
    · simpa [d, ha] using ratio_eigen σ (A := fun _ : ι => a) (c := c)
        (Q := q) (fun _ => ha) hci j hj i
  have hσc : ∀ i, σ (c i) = d i * σ (c j) := by
    intro i
    have hs : σ (c j) ≠ 0 := (map_ne_zero σ).mpr hj
    have h := hd i
    change σ (c i / c j) = d i at h
    rw [map_div₀, div_eq_iff hs] at h
    exact h
  have hc := congrArg (MvPolynomial.eval (fun _ : ι => (0 : U))) he
  rw [twist_add, twist_linear, twist_C] at hc
  simp [map_sum, lin] at hc
  have hsum : (∑ i, σ (c i) * B i) = (∑ i, d i * B i) * σ (c j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hσc i]; ring
  rw [hsum] at hc
  have hs : σ (c j) ≠ 0 := (map_ne_zero σ).mpr hj
  refine ⟨d, u / c j, by simp [d, hj], hd, ?_⟩
  rw [map_div₀]
  field_simp [hj, hs]
  linear_combination u * hci j - c j * hc

/-- 命题 1.2 的抽象消元结论。非平凡乘子无特征向量时，须保留最高项权重
恰等于线性权重的分支。另一分支给出固定系数、同权支撑与非齐次差分关系。 -/
theorem resonance_or_fixed_relation {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (hTop : ∀ (i : ι) (m : ι →₀ ℕ), m ≠ 0 →
      (∏ j ∈ m.support, A j ^ m j) ^ p ≠ A i →
      ∀ x : U, σ x = ((∏ j ∈ m.support, A j ^ m j) ^ p / A i) * x → x = 0)
    (hPair : ∀ i j, A i ≠ A j → ∀ x : U, σ x = (A j / A i) * x → x = 0)
    (P : MvPolynomial ι U) (hP : ∀ u : U, P ≠ C u) (q : U) (he : IsEigenWith σ A B q P) :
    (∃ (i : ι) (m : ι →₀ ℕ), m ≠ 0 ∧ (∏ j ∈ m.support, A j ^ m j) ^ p = A i) ∨
    ∃ (j : ι) (d : ι → U) (u : U), d j = 1 ∧ (∀ i, σ (d i) = d i) ∧
      (∀ i, d i ≠ 0 → A i = A j) ∧
      u = σ u / A j + (∑ i, d i * B i) / A j := by
  classical
  by_cases hr : ∃ (i : ι) (m : ι →₀ ℕ), m ≠ 0 ∧ (∏ j ∈ m.support, A j ^ m j) ^ p = A i
  · exact Or.inl hr
  right
  obtain ⟨c, b, Q, hsome, hG⟩ := exists_linear_add_pow_eigen (p := p) σ A B hA P hP q he
  have hci := fun i => coeff_eigen_linear σ A B hG i
  obtain ⟨a, rfl⟩ := pow_part_mem_C σ A B hA hG
    (fun i m hm => hTop i m hm (fun h => hr ⟨i, m, hm, h⟩)) hsome
  obtain ⟨j, hj⟩ := hsome
  let d := fun i => c i / c j
  have hd : ∀ i, d i ≠ 0 → A i = A j := by
    intro i hi
    by_contra hn
    exact hi (hPair i j hn _ (ratio_eigen σ hA hci j hj i))
  have hf : ∀ i, σ (d i) = d i := by
    intro i
    by_cases hz : d i = 0
    · simp [hz]
    · simpa [d, hd i hz, hA j] using ratio_eigen σ hA hci j hj i
  refine ⟨j, d, a ^ p / c j, div_self hj, hf, hd, ?_⟩
  change twist σ A B _ = C Q * _ at hG
  rw [twist_add, twist_linear, twist_pow, twist_C] at hG
  have hc := congrArg (MvPolynomial.eval (fun _ : ι => (0 : U))) hG
  simp [map_sum, lin] at hc
  have hs : σ (c j) ≠ 0 := (map_ne_zero σ).mpr hj
  have hn : ∀ i, σ (c i) = d i * σ (c j) := by
    intro i
    have h := hf i
    change σ (c i / c j) = d i at h
    rw [map_div₀, div_eq_iff hs] at h
    exact h
  have hsum : (∑ i, σ (c i) * B i) = (∑ i, d i * B i) * σ (c j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hn i]; ring
  rw [hsum] at hc
  rw [map_div₀, map_pow]
  field_simp [hj, hs, hA j]
  linear_combination (a ^ p) * hci j - c j * hc

/-- 有理数值阶允许完美闭包中的反复取 p 次根；若扭转保阶，非零阶乘子的正次幂无非零特征向量。 -/
theorem no_eigen_positive_power_of_order (σ : U ≃+* U) (v : U → ℚ)
    (hv : ∀ x y : U, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)
    (hσ : ∀ x, v (σ x) = v x) {a : U} (ha : a ≠ 0) (hva : v a ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {x : U} (hx : σ x = a ^ n * x) : x = 0 := by
  by_contra h
  have h1 := hv 1 1 one_ne_zero one_ne_zero
  simp only [one_mul] at h1
  have hp (m : ℕ) : v (a ^ m) = (m : ℚ) * v a := by
    induction m with
    | zero => simp; linarith
    | succ m ih => rw [pow_succ, hv _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]; ring
  have he := congrArg v hx
  rw [hσ, hv _ _ (pow_ne_zero _ ha) h, hp] at he
  have hz : (n : ℚ) * v a = 0 := by linarith
  exact (mul_ne_zero (by exact_mod_cast hn) hva) hz

/-- 同权时只需排除正整数次幂的特征向量；输出的固定系数至少有一个为一。 -/
theorem fixed_relation_of_common_weight {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    (σ : U ≃+* U) (a : U) (ha : a ≠ 0) (B : ι → U)
    (hpos : ∀ (n : ℕ), n ≠ 0 → ∀ x : U, σ x = a ^ n * x → x = 0)
    (P : MvPolynomial ι U) (hP : ∀ u : U, P ≠ C u) (q : U)
    (he : IsEigenWith σ (fun _ => a) B q P) :
    ∃ (j : ι) (d : ι → U) (u : U), d j = 1 ∧ (∀ i, σ (d i) = d i) ∧
      u = σ u / a + (∑ i, d i * B i) / a := by
  classical
  have weight (m : ι →₀ ℕ) (hm : m ≠ 0) :
      ∃ n : ℕ, n ≠ 0 ∧ (∏ j ∈ m.support, a ^ m j) ^ p = a ^ n * a := by
    let s := ∑ j ∈ m.support, m j
    have hs : s ≠ 0 := by
      intro h
      apply hm
      ext i
      by_cases hi : i ∈ m.support
      · exact (Finset.sum_eq_zero_iff.mp h) i hi
      · simpa using Finsupp.notMem_support_iff.mp hi
    have hp := (Fact.out : p.Prime).two_le
    have hsp : 2 ≤ s * p := (by simpa using Nat.mul_le_mul (show 1 ≤ s by omega) hp)
    refine ⟨s * p - 1, by omega, ?_⟩
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_succ]
    congr 1
    change s * p = s * p - 1 + 1
    omega
  obtain hr | ⟨j,d,u,hj,hf,_,hu⟩ := resonance_or_fixed_relation σ (fun _ : ι => a) B
    (fun _ => ha) (fun i m hm _ x hx => by
      obtain ⟨n,hn,heq⟩ := weight m hm
      apply hpos n hn x
      simpa [heq, ha] using hx)
    (fun _ _ h => (h rfl).elim) P hP q he
  · obtain ⟨i,m,hm,heq⟩ := hr
    obtain ⟨n,hn,hw⟩ := weight m hm
    have hpow : a ^ n = 1 := (mul_left_inj' ha).mp (hw.symm.trans (heq.trans (one_mul a).symm))
    exact absurd (hpos n hn 1 (by simp [hpow])) one_ne_zero
  · exact ⟨j,d,u,hj,hf,hu⟩

end FormalDerivativeSchanuel.Kubota
