import FormalDerivativeSchanuel.GelfondSchneider.GsVanish
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 4000000

/-!
# Gelfond–Schneider：收缩行列式的解析上界

第五个逻辑块（b）：消失阶 \(m<T\) 加 Taylor 拉格朗日余项给出

\[
|\delta| = |F(\log a)| \leqslant \frac{|\log a|^{T}}{T!}\,
\max_{t\in[0,\log a]}|F^{(T)}(t)| .
\]

\(F^{(T)}\) 的排列展开逐元估计：符号因子绝对值 \(1\)；
\(\prod_r \mu_r^{j_r}\) 被 \(C_\mu^{\sum j}\) 控制，
\(C_\mu = D(1+|b|)\)；频率和 \(|\sum_r \mu_{\sigma r}u_r|\) 被
\(A=(KR)C_\mu K\) 控制；指数在 \(|t|\leqslant|\log a|\) 上被
\(e^{A|\log a|}\) 控制。共 \((KR)!\) 个排列。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Matrix Finset Set SixExponentials

noncomputable section

/-- 频率绝对值上界 \(C_\mu=D(1+|b|)\)。 -/
def gsCmu (b : ℝ) (D : ℕ) : ℝ := (D : ℝ) * (1 + |b|)

/-- 节点绝对值上界 \(A=(KR)\,C_\mu\,K\)。 -/
def gsA (b : ℝ) (D K R : ℕ) : ℝ := (K * R : ℝ) * gsCmu b D * (K : ℝ)

/-- 导数总上界 \(M=(KR)!\,C_\mu^{\sum j}A^{T}e^{A|\log a|}\)。 -/
def gsM (a b : ℝ) (D K R : ℕ) : ℝ :=
  (Nat.factorial (K * R) : ℝ) * gsCmu b D ^ (K * (R * (R - 1) / 2)) *
    gsA b D K R ^ (gsT K R) * Real.exp (gsA b D K R * |Real.log a|)

theorem gsCmu_nonneg (b : ℝ) (D : ℕ) : 0 ≤ gsCmu b D := by
  unfold gsCmu
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith [abs_nonneg b])

theorem gsA_nonneg (b : ℝ) (D K R : ℕ) : 0 ≤ gsA b D K R := by
  show 0 ≤ (K : ℝ) * (R : ℝ) * gsCmu b D * (K : ℝ)
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (gsCmu_nonneg b D)) (Nat.cast_nonneg _)

/-- 单个频率的绝对值上界。 -/
theorem abs_gsFreq_le {b : ℝ} {D : ℕ} (mn : Fin D × Fin D) :
    |gsFreq b D mn| ≤ gsCmu b D := by
  unfold gsFreq gsCmu
  calc |(mn.1 : ℝ) + (mn.2 : ℝ) * b|
      ≤ |(mn.1 : ℝ)| + |(mn.2 : ℝ) * b| := abs_add_le _ _
    _ = (mn.1 : ℝ) + (mn.2 : ℝ) * |b| := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (D : ℝ) + (D : ℝ) * |b| := by
        gcongr
        · exact_mod_cast (Fin.isLt mn.1).le
        · exact_mod_cast (Fin.isLt mn.2).le
    _ = (D : ℝ) * (1 + |b|) := by ring

/-- 单个节点的绝对值上界。 -/
theorem abs_u_le {K R : ℕ} (c : Fin (K * R)) :
    |(((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ)| ≤ (K : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.succ_le_of_lt (Fin.isLt (finProdEquiv K R c).1)

/-- 排列频率和的绝对值上界。 -/
theorem abs_a_le {b : ℝ} {D K R : ℕ} (e : Fin (K * R) ≃ Fin D × Fin D)
    (σ : Equiv.Perm (Fin (K * R))) :
    |∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
        (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)| ≤
      gsA b D K R := by
  classical
  calc |∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
          (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)|
      ≤ ∑ i : Fin (K * R),
          |gsFreq b D (e (σ i)) * (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (K * R), gsCmu b D * (K : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_gsFreq_le _) (abs_u_le i)
          (abs_nonneg _) (gsCmu_nonneg b D)
    _ = (K * R : ℝ) * (gsCmu b D * (K : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin]
        ring
    _ = gsA b D K R := by
        simp only [gsA]
        ring

/-- 排列系数乘积的绝对值上界。 -/
theorem abs_prod_gsFreq_le {b : ℝ} {D K R : ℕ} (e : Fin (K * R) ≃ Fin D × Fin D)
    (σ : Equiv.Perm (Fin (K * R))) :
    |∏ i : Fin (K * R), gsFreq b D (e (σ i)) ^ (finProdEquiv K R i).2.val| ≤
      gsCmu b D ^ (∑ i : Fin (K * R), (finProdEquiv K R i).2.val) := by
  classical
  calc |∏ i : Fin (K * R), gsFreq b D (e (σ i)) ^ (finProdEquiv K R i).2.val|
      = ∏ i : Fin (K * R),
          |gsFreq b D (e (σ i))| ^ (finProdEquiv K R i).2.val := by
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun i _ => abs_pow _ _
    _ ≤ ∏ i : Fin (K * R), gsCmu b D ^ (finProdEquiv K R i).2.val :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (abs_gsFreq_le _) _)
    _ = gsCmu b D ^ (∑ i : Fin (K * R), (finProdEquiv K R i).2.val) :=
        Finset.prod_pow_eq_pow_sum _ _ _

/-- \(|t|\leqslant|x|\) 对 \(t\in\operatorname{uIcc}0x\)。 -/
theorem abs_le_of_mem_uIcc_zero {t x : ℝ} (ht : t ∈ Set.uIcc 0 x) : |t| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [Set.uIcc_of_le hx] at ht
    rw [abs_of_nonneg hx, abs_of_nonneg ht.1]
    exact ht.2
  · rw [Set.uIcc_comm, Set.uIcc_of_le hx] at ht
    rw [abs_of_nonpos hx, abs_of_nonpos ht.2]
    exact neg_le_neg ht.1

/-- 指数因子在区间上的上界。 -/
theorem exp_a_le {a : ℝ} (_ha : 0 < a) {b : ℝ} {D K R : ℕ}
    (e : Fin (K * R) ≃ Fin D × Fin D) (σ : Equiv.Perm (Fin (K * R)))
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (Real.log a)) :
    Real.exp (∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
        (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ) * t) ≤
      Real.exp (gsA b D K R * |Real.log a|) := by
  classical
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
      (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ) * t =
      (∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
        (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)) * t :=
    (Finset.sum_mul _ _ _).symm
  rw [hsum]
  calc (∑ i, gsFreq b D (e (σ i)) *
        (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)) * t
      ≤ |∑ i, gsFreq b D (e (σ i)) * (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)| * |t| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
      _ ≤ gsA b D K R * |Real.log a| :=
          mul_le_mul (abs_a_le e σ) (abs_le_of_mem_uIcc_zero ht)
            (abs_nonneg _) (gsA_nonneg b D K R)

/-- \(gsF\) 的排列和表示。 -/
theorem gsF_eq_expSum (b : ℝ) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    gsF b D K R e =
      expSumOn (univ : Finset (Equiv.Perm (Fin (K * R))))
        (fun σ => ∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
          (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ))
        (fun σ => (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin (K * R), gsFreq b D (e (σ i)) ^ (finProdEquiv K R i).2.val) := by
  classical
  funext x
  unfold gsF
  show (Matrix.of (fun r c => gsFreq b D (e r) ^ (finProdEquiv K R c).2.val *
      Real.exp (gsFreq b D (e r) *
        (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ) * x))).det = _
  unfold expSumOn
  rw [expDet_perm]

/-- \(gsF\) 光滑。 -/
theorem contDiff_gsF (b : ℝ) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    ContDiff ℝ ⊤ (gsF b D K R e) := by
  classical
  rw [gsF_eq_expSum]
  unfold expSumOn
  refine ContDiff.sum (f := fun σ x =>
      ((Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (K * R),
        gsFreq b D (e (σ i)) ^ (finProdEquiv K R i).2.val) *
      Real.exp ((∑ i : Fin (K * R), gsFreq b D (e (σ i)) *
        (((finProdEquiv K R i).1.val + 1 : ℕ) : ℝ)) * x)) ?_
  intro σ _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- **零阶消失的 Taylor 估计**：若 \(f\) 光滑且 \(f^{(m)}(0)=0\)（\(m<T\)），则
\(|f(x)|\leqslant |x|^{T}/T!\cdot\max_{[0,x]}|f^{(T)}|\)。 -/
theorem abs_iteratedDeriv_zero_order_le (T : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hvan : ∀ m < T, iteratedDeriv m f 0 = 0) {x M : ℝ}
    (hM : ∀ t ∈ Set.uIcc 0 x, |iteratedDeriv T f t| ≤ M) :
    |f x| ≤ |x| ^ T / (Nat.factorial T : ℝ) * M := by
  classical
  have hmem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x := by
    rcases le_total 0 x with h | h
    · rw [Set.uIcc_of_le h]
      exact ⟨le_refl _, h⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le h]
      exact ⟨h, le_refl _⟩
  have hxu : x ∈ Set.uIcc (0 : ℝ) x := by
    rcases le_total 0 x with h | h
    · rw [Set.uIcc_of_le h]
      exact ⟨h, le_refl _⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le h]
      exact ⟨le_refl _, h⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 hmem)
  induction T with
  | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hM x hxu
  | succ n ih =>
      rcases eq_or_ne x 0 with rfl | hx0
      · have h0 : f 0 = 0 := hvan 0 (by omega)
        rw [h0, abs_zero]
        positivity
      · obtain ⟨x', hx', hEq⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ))
            (Ne.symm hx0) ((hf.of_le le_top).contDiffOn)
        have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) x) :=
          uniqueDiffOn_uIcc (Ne.symm hx0)
        have htf : taylorWithinEval f n (Set.uIcc (0 : ℝ) x) 0 x = 0 := by
          rw [taylor_within_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [iteratedDerivWithin_eq_iteratedDeriv hu
              (hf.contDiffAt.of_le le_top) hmem,
            hvan k (Finset.mem_range.mp hk)]
          simp
        rw [htf, sub_zero, sub_zero] at hEq
        rw [hEq]
        have hM' : |iteratedDeriv (n + 1) f x'| ≤ M :=
          hM x' (Set.uIoo_subset_uIcc_self hx')
        calc |iteratedDeriv (n + 1) f x' * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)|
            = |iteratedDeriv (n + 1) f x'| * |x| ^ (n + 1) /
                (Nat.factorial (n + 1) : ℝ) := by
                rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
          _ ≤ M * |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
                gcongr
          _ = |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * M := by ring

/-- \(gsF\) 的 \(T\) 阶导数在区间上的逐点上界。 -/
theorem iteratedDeriv_gsF_abs_le {a : ℝ} (ha : 0 < a) {b : ℝ} {D K R : ℕ}
    (e : Fin (K * R) ≃ Fin D × Fin D) {t : ℝ} (ht : t ∈ Set.uIcc 0 (Real.log a)) :
    |iteratedDeriv (gsT K R) (gsF b D K R e) t| ≤ gsM a b D K R := by
  classical
  set μ : Fin (K * R) → ℝ := fun r => gsFreq b D (e r)
  set uu : Fin (K * R) → ℝ := fun c => (((finProdEquiv K R c).1.val + 1 : ℕ) : ℝ)
  set jj : Fin (K * R) → ℕ := fun c => (finProdEquiv K R c).2.val
  have hg : gsF b D K R e =
      fun x => (Matrix.of (fun r c => μ r ^ jj c * Real.exp (μ r * uu c * x))).det := rfl
  rw [hg, iteratedDeriv_expDet]
  have hW0 : 0 ≤ gsCmu b D ^ (∑ i : Fin (K * R), jj i) * gsA b D K R ^ gsT K R :=
    mul_nonneg (pow_nonneg (gsCmu_nonneg b D) _) (pow_nonneg (gsA_nonneg b D K R) _)
  have hsign : ∀ σ : Equiv.Perm (Fin (K * R)), |(Equiv.Perm.sign σ : ℝ)| ≤ 1 := by
    intro σ
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ)
    · rw [h] <;> norm_num
    · rw [h] <;> norm_num
  have hterm : ∀ σ : Equiv.Perm (Fin (K * R)),
      |(Equiv.Perm.sign σ : ℝ) * (∏ i, μ (σ i) ^ jj i) *
          (∑ i, μ (σ i) * uu i) ^ gsT K R| ≤
        gsCmu b D ^ (∑ i : Fin (K * R), jj i) * gsA b D K R ^ gsT K R := by
    intro σ
    rw [abs_mul, abs_mul]
    have h2 : |∏ i, μ (σ i) ^ jj i| ≤ gsCmu b D ^ ∑ i : Fin (K * R), jj i :=
      abs_prod_gsFreq_le e σ
    have h3 : |(∑ i, μ (σ i) * uu i) ^ gsT K R| ≤ gsA b D K R ^ gsT K R := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_a_le e σ) _
    have h4 : |(Equiv.Perm.sign σ : ℝ)| * |∏ i, μ (σ i) ^ jj i| ≤
        1 * gsCmu b D ^ ∑ i : Fin (K * R), jj i :=
      mul_le_mul (hsign σ) h2 (abs_nonneg _) zero_le_one
    rw [one_mul] at h4
    exact mul_le_mul h4 h3 (abs_nonneg _) (pow_nonneg (gsCmu_nonneg b D) _)
  have hexpb : ∀ σ : Equiv.Perm (Fin (K * R)),
      Real.exp ((∑ i, μ (σ i) * uu i) * t) ≤
        Real.exp (gsA b D K R * |Real.log a|) := by
    intro σ
    calc Real.exp ((∑ i, μ (σ i) * uu i) * t)
        = Real.exp (∑ i, μ (σ i) * uu i * t) := by rw [Finset.sum_mul]
      _ ≤ Real.exp (gsA b D K R * |Real.log a|) := exp_a_le ha e σ ht
  calc |∑ σ : Equiv.Perm (Fin (K * R)),
          (Equiv.Perm.sign σ : ℝ) * (∏ i, μ (σ i) ^ jj i) *
            (∑ i, μ (σ i) * uu i) ^ gsT K R * Real.exp ((∑ i, μ (σ i) * uu i) * t)|
      ≤ ∑ σ : Equiv.Perm (Fin (K * R)),
          |(Equiv.Perm.sign σ : ℝ) * (∏ i, μ (σ i) ^ jj i) *
            (∑ i, μ (σ i) * uu i) ^ gsT K R * Real.exp ((∑ i, μ (σ i) * uu i) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin (K * R)),
          |(Equiv.Perm.sign σ : ℝ) * (∏ i, μ (σ i) ^ jj i) *
            (∑ i, μ (σ i) * uu i) ^ gsT K R| * Real.exp ((∑ i, μ (σ i) * uu i) * t) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ ∑ σ : Equiv.Perm (Fin (K * R)),
          (gsCmu b D ^ (∑ i : Fin (K * R), jj i) * gsA b D K R ^ gsT K R) *
            Real.exp (gsA b D K R * |Real.log a|) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          exact mul_le_mul (hterm σ) (hexpb σ) (Real.exp_pos _).le hW0
    _ = gsM a b D K R := by
          rw [Finset.sum_const]
          rw [show (Finset.univ : Finset (Equiv.Perm (Fin (K * R)))).card =
                Nat.factorial (K * R) from by
                  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
          rw [nsmul_eq_mul, show (∑ i : Fin (K * R), jj i) = K * (R * (R - 1) / 2) from
            sum_jval K R]
          unfold gsM
          ring

/-- **解析上界**：\(|\delta|\leqslant|\log a|^{T}/T!\cdot M\)。 -/
theorem gsDelta_abs_le {a : ℝ} (ha : 0 < a) {b : ℝ} (D K R : ℕ)
    (e : Fin (K * R) ≃ Fin D × Fin D) :
    |gsDelta a b D K R e| ≤
      |Real.log a| ^ (gsT K R) / (Nat.factorial (gsT K R) : ℝ) * gsM a b D K R := by
  classical
  rw [gsDelta_eq_gsF]
  refine abs_iteratedDeriv_zero_order_le (gsT K R) (contDiff_gsF b D K R e)
    (fun m hm => iteratedDeriv_gsF_zero e hm) (x := Real.log a) (M := gsM a b D K R) ?_
  intro t ht
  exact iteratedDeriv_gsF_abs_le ha e ht

end
end GelfondSchneider
end FormalDerivativeSchanuel
