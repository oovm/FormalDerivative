import FormalDerivativeSchanuel.GelfondSchneider.GsSetup
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gelfond–Schneider：收缩行列式的消失阶

第五个逻辑块（a）：解析上界的前半——节点收缩行列式

\[
F(x)=\det\bigl[\ \mu_r^{\,j_c}\,\mathrm{e}^{\mu_r u_c x}\ \bigr]_{r,c}
\]

在原点的消失阶。GS 参数下 \(\sum_c j_c+T=\binom{KR}{2}\)，
\(T=KR^{2}(K-1)/2\)，于是

\[
m<T\ \Longrightarrow\ F^{(m)}(0)=0 .
\]

证明路线：先把行列式按排列展开成指数和
\(F(x)=\sum_\sigma\operatorname{sgn}\sigma\,c_\sigma\mathrm{e}^{\mu_\sigma x}\)，
逐次求导得 \(F^{(m)}(0)=\sum_\sigma\operatorname{sgn}\sigma\,c_\sigma\mu_\sigma^m\)；
再用多重定理（词形式 \((\sum z_i)^m=\sum_{p}\prod z_{p(t)}\)）展开 \(\mu_\sigma^m\)，
按出现次数 \(g_c=\#\{t:p(t)=c\}\) 分组，内层 \(\sigma\)-和恰为
\(\det[\mu_r^{\,j_c+g_c}]\)；\(m<T\) 迫使 \(\sum(j+g)<\binom N2\)，
而 \(N\) 个互异非负整数之和至少 \(\binom N2\)，故 \(j+g\) 非单射，
两列相同使行列式为零。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Matrix Finset SixExponentials

/-- 词计数：指标 \(i\) 在词 \(p\) 中出现的次数。 -/
def wordCount {m N : ℕ} (p : Fin m → Fin N) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun t : Fin m => p t = i)).card

/-- 乘积按出现次数分组：\(\prod_t f(p\,t)=\prod_i f(i)^{g_i}\)。 -/
theorem prod_pow_wordCount {m N : ℕ} (p : Fin m → Fin N) (f : Fin N → ℝ) :
    ∏ t : Fin m, f (p t) = ∏ i : Fin N, f i ^ wordCount p i := by
  classical
  have h1 : ∏ i : Fin N, f i ^ wordCount p i =
      ∏ i : Fin N, ∏ t ∈ univ.filter (fun t => p t = i), f i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [wordCount, ← Finset.prod_const]
  have h2 : ∏ i : Fin N, ∏ t ∈ univ.filter (fun t => p t = i), f i =
      ∏ i : Fin N, ∏ t ∈ univ.filter (fun t => p t = i), f (p t) := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [ht.2]
  have hb : (univ : Finset (Fin N)).biUnion
      (fun i => univ.filter (fun t : Fin m => p t = i)) = univ := by
    ext t
    simp
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin N)) : Set (Fin N))
      (fun i => univ.filter (fun t : Fin m => p t = i)) := by
    intro i _ j _ hij
    show Disjoint (univ.filter (fun t : Fin m => p t = i))
      (univ.filter (fun t : Fin m => p t = j))
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_filter] at hx hy
    exact hij ((hy.2.symm.trans hx.2).symm)
  rw [h1, h2, ← Finset.prod_biUnion hd, hb]

/-- 词计数总和等于词长：\(\sum_i g_i=m\)。 -/
theorem sum_wordCount {m N : ℕ} (p : Fin m → Fin N) :
    ∑ i : Fin N, wordCount p i = m := by
  classical
  have h1 : ∀ i : Fin N, wordCount p i = ∑ t : Fin m, if p t = i then 1 else 0 := by
    intro i
    rw [wordCount, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  calc ∑ i, wordCount p i = ∑ i : Fin N, ∑ t : Fin m, if p t = i then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ t : Fin m, ∑ i : Fin N, if p t = i then 1 else 0 := Finset.sum_comm
    _ = ∑ t : Fin m, 1 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = m := by simp

/-- \(N\) 个互异非负整数之和至少 \(\binom N2\)。 -/
theorem card_choose_le_sum (s : Finset ℕ) :
    s.card * (s.card - 1) / 2 ≤ ∑ x ∈ s, x := by
  classical
  set n := s.card with hn
  set o : Fin n ≃o ↥s := Finset.orderIsoOfFin s hn
  have hmono : ∀ i j : Fin n, i < j → (o i : ℕ) < (o j : ℕ) := by
    intro i j hij
    by_contra h
    have hle : j ≤ i := by
      rw [← o.le_iff_le]
      exact Nat.not_lt.mp h
    omega
  have hge : ∀ (i : Fin n), (i : ℕ) ≤ (o i : ℕ) := by
    have h : ∀ (k : ℕ) (i : Fin n), (i : ℕ) ≤ k → (i : ℕ) ≤ (o i : ℕ) := by
      intro k
      induction k with
      | zero => intro i _; omega
      | succ k ih =>
          intro i hi
          rcases Nat.lt_or_ge (i : ℕ) (k + 1) with hlt | hge'
          · exact ih i (by omega)
          · have hval : (i : ℕ) = k + 1 := by omega
            have hk : k < n := by
              have := Fin.isLt i
              omega
            have hlt' : (o ⟨k, hk⟩ : ℕ) < (o i : ℕ) :=
              hmono ⟨k, hk⟩ i (by
                rw [Fin.lt_iff_val_lt_val, Fin.val_mk]
                omega)
            have hprev : (k : ℕ) ≤ (o ⟨k, hk⟩ : ℕ) :=
              ih ⟨k, hk⟩ (by rw [Fin.val_mk])
            omega
    intro i
    exact h i.val i (Nat.le_refl _)
  have hsum : ∑ i : Fin n, (o i : ℕ) = ∑ x ∈ s, x := by
    classical
    have h2 : ∑ x : ↥s, (x : ℕ) = ∑ i : Fin n, (o i : ℕ) :=
      Fintype.sum_equiv o.toEquiv.symm (fun x => (x : ℕ)) (fun i => (o i : ℕ))
        (fun i => by simp)
    rw [← h2]
    exact Finset.sum_attach s (fun x => (x : ℕ))
  calc n * (n - 1) / 2 = ∑ i : Fin n, (i : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℕ)) n, Finset.sum_range_id]
    _ ≤ ∑ i : Fin n, (o i : ℕ) :=
        Finset.sum_le_sum fun i _ => hge i
    _ = ∑ x ∈ s, x := hsum

/-- 收缩行列式的排列展开。 -/
theorem expDet_perm (N : ℕ) (μ u : Fin N → ℝ) (j : Fin N → ℕ) (x : ℝ) :
    (Matrix.of (fun r c => μ r ^ j c * Real.exp (μ r * u c * x))).det =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
        (∏ i : Fin N, μ (σ i) ^ j i) *
        Real.exp ((∑ i : Fin N, μ (σ i) * u i) * x) := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def]
  rw [zsmul_eq_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul, mul_assoc]

/-- 收缩行列式的迭代导数（排列形式）。 -/
theorem iteratedDeriv_expDet (N : ℕ) (μ u : Fin N → ℝ) (j : Fin N → ℕ)
    (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y => (Matrix.of (fun r c =>
        μ r ^ j c * Real.exp (μ r * u c * y))).det) x =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
        (∏ i : Fin N, μ (σ i) ^ j i) * (∑ i : Fin N, μ (σ i) * u i) ^ m *
        Real.exp ((∑ i : Fin N, μ (σ i) * u i) * x) := by
  classical
  set cc : Equiv.Perm (Fin N) → ℝ :=
    fun σ => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, μ (σ i) ^ j i with hcc
  set aa : Equiv.Perm (Fin N) → ℝ := fun σ => ∑ i : Fin N, μ (σ i) * u i with haa
  have heq : (fun y => (Matrix.of (fun r c =>
      μ r ^ j c * Real.exp (μ r * u c * y))).det) =
      expSumOn (Finset.univ : Finset (Equiv.Perm (Fin N))) aa cc := by
    funext y
    unfold expSumOn
    rw [expDet_perm]
  rw [heq, iteratedDeriv_expSumOn]

/-- 幂矩阵在指数函数非单射时行列式为零（两列相同）。 -/
theorem det_pow_eq_zero_of_not_injective {N : ℕ} (μ : Fin N → ℝ) {p : Fin N → ℕ}
    (hp : ¬Function.Injective p) :
    (Matrix.of (fun r c => μ r ^ (p c))).det = 0 := by
  classical
  obtain ⟨c₁, c₂, hp12, hne⟩ : ∃ c₁ c₂, p c₁ = p c₂ ∧ c₁ ≠ c₂ := by
    by_contra h
    apply hp
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hab, hne⟩
  exact Matrix.det_zero_of_column_eq hne
    (fun k => by simp only [Matrix.of_apply]; rw [hp12])

/-- **消失阶**（一般形式）。设 \(\sum_c j_c+T=\binom N2\)，则 \(m<T\) 时
\(F^{(m)}(0)=0\)。 -/
theorem expDet_iteratedDeriv_zero {N : ℕ} (μ u : Fin N → ℝ) {j : Fin N → ℕ} {T : ℕ}
    (hjT : (∑ c : Fin N, j c) + T = N * (N - 1) / 2) {m : ℕ} (hm : m < T) :
    iteratedDeriv m (fun x => (Matrix.of (fun r c =>
        μ r ^ j c * Real.exp (μ r * u c * x))).det) 0 = 0 := by
  classical
  rw [iteratedDeriv_expDet]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have h1 : ∀ σ : Equiv.Perm (Fin N),
      (∑ i : Fin N, μ (σ i) * u i) ^ m =
        ∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
          ∏ i : Fin N, μ (σ i) ^ wordCount p i := by
    intro σ
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, prod_pow_wordCount (f := fun i => μ (σ i)), mul_comm]
  have hrew : ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
      (∏ i : Fin N, μ (σ i) ^ j i) * (∑ i : Fin N, μ (σ i) * u i) ^ m =
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
        (∏ i : Fin N, μ (σ i) ^ j i) *
        (∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
          ∏ i : Fin N, μ (σ i) ^ wordCount p i) :=
    Finset.sum_congr rfl fun σ _ => congrArg
      (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin N, μ (σ i) ^ j i) * t) (h1 σ)
  rw [hrew]
  have h2 : ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
      (∏ i : Fin N, μ (σ i) ^ j i) *
      (∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
        ∏ i : Fin N, μ (σ i) ^ wordCount p i) =
      ∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin N, μ (σ i) ^ (j i + wordCount p i) := by
    classical
    calc ∑ σ, (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin N, μ (σ i) ^ j i) *
          (∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
            ∏ i : Fin N, μ (σ i) ^ wordCount p i)
        = ∑ σ, ∑ p : Fin m → Fin N,
            (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin N, μ (σ i) ^ j i) *
              ((∏ t : Fin m, u (p t)) * ∏ i : Fin N, μ (σ i) ^ wordCount p i) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ p : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin N),
              (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin N, μ (σ i) ^ j i) *
                ((∏ t : Fin m, u (p t)) * ∏ i : Fin N, μ (σ i) ^ wordCount p i) :=
              Finset.sum_comm
          _ = ∑ p : Fin m → Fin N, (∏ t : Fin m, u (p t)) *
              ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
                ∏ i : Fin N, μ (σ i) ^ (j i + wordCount p i) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              calc ∑ σ, (Equiv.Perm.sign σ : ℝ) * (∏ i, μ (σ i) ^ j i) *
                    ((∏ t, u (p t)) * ∏ i, μ (σ i) ^ wordCount p i)
                  = ∑ σ, (∏ t, u (p t)) *
                      ((Equiv.Perm.sign σ : ℝ) * ∏ i, μ (σ i) ^ (j i + wordCount p i)) := by
                      refine Finset.sum_congr rfl fun σ _ => ?_
                      rw [show ∏ i : Fin N, μ (σ i) ^ (j i + wordCount p i) =
                            (∏ i : Fin N, μ (σ i) ^ j i) *
                              ∏ i : Fin N, μ (σ i) ^ wordCount p i from by
                        rw [← Finset.prod_mul_distrib,
                          Finset.prod_congr rfl (fun i _ => pow_add _ _ _)] ]
                      simp [mul_comm, mul_assoc, mul_left_comm]
                  _ = (∏ t, u (p t)) * ∑ σ, (Equiv.Perm.sign σ : ℝ) *
                      ∏ i, μ (σ i) ^ (j i + wordCount p i) :=
                      (Finset.mul_sum _ _ _).symm
  rw [h2]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h3 : ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin N, μ (σ i) ^ (j i + wordCount p i) =
      (Matrix.of (fun r c => μ r ^ (j c + wordCount p c))).det := by
    classical
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hnotinj : ¬Function.Injective (fun c => j c + wordCount p c) := by
    intro hinj
    have hcard : ((univ : Finset (Fin N)).image (fun c => j c + wordCount p c)).card = N := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
        Fintype.card_fin]
    have hsum2 : ∑ x ∈ (univ : Finset (Fin N)).image (fun c => j c + wordCount p c), x =
        (∑ c : Fin N, j c) + m := by
      classical
      rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
      rw [Finset.sum_add_distrib, sum_wordCount]
    have hle : N * (N - 1) / 2 ≤ (∑ c : Fin N, j c) + m := by
      calc N * (N - 1) / 2
          = ((univ : Finset (Fin N)).image (fun c => j c + wordCount p c)).card *
              (((univ : Finset (Fin N)).image (fun c => j c + wordCount p c)).card - 1) / 2 := by
                rw [hcard]
            _ ≤ ∑ x ∈ (univ : Finset (Fin N)).image (fun c => j c + wordCount p c), x :=
                card_choose_le_sum _
            _ = (∑ c : Fin N, j c) + m := hsum2
    rw [← hjT] at hle
    omega
  rw [h3, det_pow_eq_zero_of_not_injective μ hnotinj, mul_zero]

/-- 消失阶参数 \(T=KR^{2}(K-1)/2\)。 -/
def gsT (K R : ℕ) : ℕ := K * R * R * (K - 1) / 2

/-- 列导数阶之和：\(\sum_c j_c=K\cdot R(R-1)/2\)。 -/
theorem sum_jval (K R : ℕ) :
    (∑ c : Fin (K * R), (finProdEquiv K R c).2.val) = K * (R * (R - 1) / 2) := by
  classical
  have h : ∑ c : Fin (K * R), (finProdEquiv K R c).2.val =
      ∑ p : Fin K × Fin R, p.2.val := by
    rw [Fintype.sum_equiv (finProdEquiv K R) (fun c => (finProdEquiv K R c).2.val)
      (fun p => p.2.val) (fun p => rfl)]
  rw [h]
  have h2 : ∑ p : Fin K × Fin R, p.2.val = ∑ _s : Fin K, ∑ j : Fin R, (j : ℕ) := by
    rw [Fintype.sum_prod_type]
  have h3 : ∑ j : Fin R, (j : ℕ) = R * (R - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℕ)) R, Finset.sum_range_id]
  rw [h2, h3, Finset.sum_const, Finset.card_fin]
  simp

/-- \(\sum_c j_c+T=\binom{KR}{2}\)。 -/
theorem gsT_add_sum_jval (K R : ℕ) :
    (∑ c : Fin (K * R), (finProdEquiv K R c).2.val) + gsT K R =
      (K * R) * (K * R - 1) / 2 := by
  rw [sum_jval, gsT]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hR : 2 ∣ R * (R - 1) := (Nat.even_mul_pred_self R).two_dvd
  have hR2 : (R * (R - 1) / 2) * 2 = R * (R - 1) := Nat.div_mul_cancel hR
  have hB : 2 ∣ K * R * R * (K - 1) := by
    have h2 : 2 ∣ K * (K - 1) := (Nat.even_mul_pred_self K).two_dvd
    have h4 : 2 ∣ K * (K - 1) * (R * R) := h2.mul_right (R * R)
    rw [show K * R * R * (K - 1) = K * (K - 1) * (R * R) by ring]
    exact h4
  have hinner : (R - 1) + R * (K - 1) = K * R - 1 := by
    have h1 : R * (K - 1) = K * R - R := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm R K]
    rw [h1]
    rcases Nat.eq_zero_or_pos R with hR0 | hR0
    · subst hR0
      simp
    · have h2 : R ≤ K * R := by
        have h : 1 * R ≤ K * R := Nat.mul_le_mul_right R (by omega : 1 ≤ K)
        rw [Nat.one_mul] at h
        exact h
      omega
  have h3 : K * (R * (R - 1) / 2) * 2 = K * R * (R - 1) := by
    rw [Nat.mul_assoc, hR2]
    ring
  have hC : (K * (R * (R - 1) / 2) + K * R * R * (K - 1) / 2) * 2 =
      (K * R) * (K * R - 1) := by
    have h2 : K * R * R * (K - 1) / 2 * 2 = K * R * R * (K - 1) :=
      Nat.div_mul_cancel hB
    calc (K * (R * (R - 1) / 2) + K * R * R * (K - 1) / 2) * 2
        = K * (R * (R - 1) / 2) * 2 + K * R * R * (K - 1) / 2 * 2 := by
          rw [Nat.add_mul]
      _ = K * R * (R - 1) + K * R * R * (K - 1) := by rw [h3, h2]
      _ = K * R * ((R - 1) + R * (K - 1)) := by ring
      _ = K * R * (K * R - 1) := by rw [hinner]
      _ = (K * R) * (K * R - 1) := by ring
  have hD : (K * R) * (K * R - 1) / 2 =
      K * (R * (R - 1) / 2) + K * R * R * (K - 1) / 2 :=
    Nat.div_eq_of_eq_mul_left (by norm_num : (0 : ℕ) < 2) hC.symm
  exact hD.symm

/-- GS 收缩行列式函数 \(F(x)=\det[\lambda_{mn}^{j}\mathrm{e}^{\lambda_{mn}(s+1)x}]\)。 -/
noncomputable def gsF (b : ℝ) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) : ℝ → ℝ :=
  fun x => (Matrix.of (fun r c =>
    gsFreq b D (e r) ^ (finProdEquiv K R c).2.val *
      Real.exp (gsFreq b D (e r) *
        (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ) * x))).det

/-- \(F(\log a)=\delta\)。 -/
theorem gsDelta_eq_gsF (a b : ℝ) (D K R : ℕ)
    (e : Fin (K * R) ≃ Fin D × Fin D) :
    gsDelta a b D K R e = gsF b D K R e (Real.log a) := by
  classical
  unfold gsDelta gsF
  show (confluentMat (fun i => gsFreq b D (e i)) (gsNode a K) R
    (finProdEquiv K R)).det =
    (Matrix.of (fun r c => gsFreq b D (e r) ^ (finProdEquiv K R c).2.val *
      Real.exp (gsFreq b D (e r) *
        (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ) * Real.log a))).det
  congr 1
  ext r c
  simp only [confluentMat_apply, gsNode, Matrix.of_apply, ← mul_assoc]

/-- **消失阶**（GS 具体参数）：\(m<T=KR^{2}(K-1)/2\) 时 \(F^{(m)}(0)=0\)。 -/
theorem iteratedDeriv_gsF_zero {b : ℝ} {D K R : ℕ}
    (e : Fin (K * R) ≃ Fin D × Fin D) {m : ℕ} (hm : m < gsT K R) :
    iteratedDeriv m (gsF b D K R e) 0 = 0 := by
  classical
  show iteratedDeriv m (fun x => (Matrix.of (fun r c =>
      gsFreq b D (e r) ^ (finProdEquiv K R c).2.val *
        Real.exp (gsFreq b D (e r) *
          (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ) * x))).det) 0 = 0
  refine expDet_iteratedDeriv_zero (fun r => gsFreq b D (e r))
    (fun c => (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ)) ?_ hm
  rw [gsT_add_sum_jval]

end GelfondSchneider
end FormalDerivativeSchanuel
