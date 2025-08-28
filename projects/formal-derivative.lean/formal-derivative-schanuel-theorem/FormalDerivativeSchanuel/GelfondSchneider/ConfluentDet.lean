import FormalDerivativeSchanuel.GelfondSchneider.ZeroCountMult
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Gelfond–Schneider：带重数插值行列式非零

第二个逻辑块：由带重数零点计数推出 confluent 取值矩阵

\[
\bigl[\ \mu_i^{\,j}\,\mathrm{e}^{\mu_i t_s}\ \bigr]_{(i,\,(s,j))}
\]

在频率 \(\mu_i\) 互异、节点 \(t_s\) 互异时行列式非零。
列由等价 `e : ι ≃ K × Fin R` 编号，即每个节点取 \(R\) 阶导数数据。

证明：若行列式为零，取核向量 \(c\ne 0\)，限制到支撑集后
\(f=\sum_i c_i\mathrm{e}^{\mu_i t}\) 在每个节点有重数至少 \(R\) 的零点，
总重数 \(\#\iota\) 与 `expSum_zero_count_mult` 的 \(\#\iota-1\) 矛盾。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Matrix Finset SixExponentials

/-- Confluent 取值矩阵：行是频率，列经 `e` 编号为（节点，导数阶）。 -/
noncomputable def confluentMat {ι : Type*} (μ : ι → ℝ) {K : Type*}
    (t : K → ℝ) (R : ℕ) (e : ι ≃ K × Fin R) : Matrix ι ι ℝ :=
  fun i j => μ i ^ (e j).2.val * Real.exp (μ i * t (e j).1)

/-- **带重数插值行列式非零**。 -/
theorem det_confluentMat_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {K : Type*} [Fintype K] [DecidableEq K]
    (μ : ι → ℝ) (hμ : Function.Injective μ) (t : K → ℝ) (ht : Function.Injective t)
    (R : ℕ) (e : ι ≃ K × Fin R) :
    (confluentMat μ t R e).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hcne, hc⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hdet
  let s : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hcne
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hμs : ∀ i ∈ s, ∀ j ∈ s, μ i = μ j → i = j := fun _ _ _ _ h => hμ h
  have hcs : ∀ i ∈ s, c i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  -- 节点值集上的重数配置：每个节点重数 R
  let pts : Finset ℝ := Finset.image t Finset.univ
  have hpts : pts.card = Fintype.card K :=
    Finset.card_image_of_injective _ ht
  let mult : ℝ → ℕ := fun p => if p ∈ pts then R else 0
  have hz : ∀ p ∈ pts, hasZeroMultAt (expSumOn s μ c) p (mult p) := by
    intro p hp
    rw [show mult p = R from dif_pos hp]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    intro j hj
    have hd : iteratedDeriv j (expSumOn s μ c) (t k) =
        ∑ i ∈ s, c i * μ i ^ j * Real.exp (μ i * t k) := by
      rw [iteratedDeriv_expSumOn]
    rw [hd]
    have hext : (∑ i ∈ s, c i * μ i ^ j * Real.exp (μ i * t k)) =
        ∑ i : ι, c i * (μ i ^ j * Real.exp (μ i * t k)) := by
      rw [show s = Finset.univ.filter (fun i => c i ≠ 0) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c i = 0 <;> simp [hi, mul_assoc]
    rw [hext]
    have hcol := congrFun hc (e.symm (k, ⟨j, hj⟩))
    convert hcol using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [confluentMat, Equiv.apply_symm_apply]
  have hle := expSum_zero_count_mult s μ c hs hμs hcs pts mult hz
    (fun p hp => dif_neg hp)
  have hcard : Fintype.card ι = Fintype.card K * R := by
    have h1 : Fintype.card ι = Fintype.card (K × Fin R) :=
      Fintype.card_congr e
    rw [h1, Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ p ∈ pts, mult p = Fintype.card ι := by
    have h1 : ∑ p ∈ pts, mult p = ∑ p ∈ pts, (R : ℕ) :=
      Finset.sum_congr rfl (fun p hp => dif_pos hp)
    rw [h1, Finset.sum_const, hpts, Nat.nsmul_eq_mul, ← hcard]
  have hscard : s.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_le _ _
  have hsc : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hmain : Fintype.card ι ≤ s.card - 1 := by
    rw [← hsum]
    exact hle
  omega

end GelfondSchneider
end FormalDerivativeSchanuel
