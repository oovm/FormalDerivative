import FormalDerivativeRiemann.DedekindReductionTable

/-!
# 同一整向量在不同模数下的共同整除条件
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset Ideal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K ι : Type*} [Field K] [Fintype ι] (b : Basis ι ℤ (𝓞 K))

noncomputable def integerRead (v : ι → ℤ) (x : 𝓞 K) : ℤ :=
  ∑ i, b.repr x i * v i

theorem tableSolution_integer_iff (v : ι → ℤ) (m : ℕ) :
    TableSolution b m (fun i => (v i : ZMod m)) ↔
      (m : ℤ) ∣ integerRead b v 1 - 1 ∧
      ∀ i j, (m : ℤ) ∣ integerRead b v (b i * b j) - v i * v j := by
  rw [tableSolution_iff]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, integerRead, Int.cast_sub, Int.cast_one,
    Int.cast_sum, Int.cast_mul, sub_eq_zero, zsmul_eq_mul]

variable [NumberField K]

theorem no_integral_reduction (hd : 1 < finrank ℚ K) (f : 𝓞 K →+* ZMod 0) : False := by
  have hk : RingHom.ker f = ⊥ := by
    have h := reduction_ker_norm K f
    exact Ideal.absNorm_eq_zero_iff.mp h
  have hi := (RingHom.injective_iff_ker_eq_bot f).mpr hk
  let g : 𝓞 K →+* ℤ := f
  have hbij : Function.Bijective g.toAddMonoidHom.toIntLinearMap :=
    ⟨hi, ZMod.ringHom_surjective f⟩
  have he := (LinearEquiv.ofBijective g.toAddMonoidHom.toIntLinearMap hbij).finrank_eq
  rw [NumberField.RingOfIntegers.rank, Module.finrank_self] at he
  exact hd.ne he.symm

theorem fixed_vector_divisor (hd : 1 < finrank ℚ K) (v : ι → ℤ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ m : ℕ, TableSolution b m (fun i => (v i : ZMod m)) → (m : ℤ) ∣ D := by
  by_cases h : integerRead b v 1 - 1 = 0
  · have hbad : ∃ i j, integerRead b v (b i * b j) - v i * v j ≠ 0 := by
      by_contra! hall
      have hv := (tableSolution_integer_iff b v 0).mpr
        ⟨by rw [h]; exact dvd_zero _, fun i j => by rw [hall]; exact dvd_zero _⟩
      exact no_integral_reduction hd (tableToReduction b 0 ⟨_,hv⟩)
    obtain ⟨i,j,hij⟩ := hbad
    exact ⟨_,hij,fun m hm => ((tableSolution_integer_iff b v m).mp hm).2 i j⟩
  exact ⟨_,h,fun m hm => ((tableSolution_integer_iff b v m).mp hm).1⟩

theorem fixed_vector_finite (hd : 1 < finrank ℚ K) (v : ι → ℤ) :
    {m : ℕ | TableSolution b m (fun i => (v i : ZMod m))}.Finite := by
  obtain ⟨D,hD,h⟩ := fixed_vector_divisor b hd v
  refine (Set.finite_Iic D.natAbs).subset ?_
  intro m hm
  have hv := Int.natAbs_dvd_natAbs.mpr (h m hm)
  rw [Int.natAbs_natCast] at hv
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hv

end FormalDerivativeRiemann.Dedekind
