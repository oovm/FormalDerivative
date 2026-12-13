import FormalDerivativeRiemann.DedekindInversePrefix

/-!
# 在平方根处截断：从短逆元系数精确恢复任意数域的 Mertens 和
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inversePrefix_sum {U N : ℕ} (hu : U ≤ N) (f : ℕ → ℂ) :
    ∑ i ∈ Icc 1 N, inversePrefix K U i * f i =
      ∑ i ∈ Icc 1 U, normInverse K i * f i := by
  rw [← sum_subset (Icc_subset_Icc_right hu)
    (f := fun i => inversePrefix K U i * f i) (by
      intro i hi hout
      have h : ¬ i ≤ U := fun h => hout (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)
      simp [inversePrefix_apply,h])]
  exact sum_congr rfl fun i hi => by rw [inversePrefix_apply,ite_eq_left (mem_Icc.mp hi).2]

theorem inversePrefix_convolution_sum {U N : ℕ} (hu : U ≤ N) (f : ArithmeticFunction ℂ) :
    ∑ n ∈ Icc 1 N, (inversePrefix K U * f) n =
      ∑ i ∈ Icc 1 U, normInverse K i * ∑ j ∈ Icc 1 (N/i), f j := by
  rw [← inversePrefix_sum K hu (fun i => ∑ j ∈ Icc 1 (N/i), f j)]
  simp only [ArithmeticFunction.mul_apply,Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  symm
  refine sum_bij (fun x _ => ⟨x.1*x.2,(x.1,x.2)⟩) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Icc] at h
    have hpos := Nat.mul_pos h.1.1 h.2.1
    have hle := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    rw [mul_comm] at hle
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
    simpa using congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => (⟨x.2.1,x.2.2⟩ : Σ _ : ℕ, ℕ)) he
  · rintro ⟨n,i,j⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h
    have he : i*j = n := h.2.1
    subst n
    have hi : 0 < i := Nat.pos_of_ne_zero fun hi => h.2.2 (by rw [hi,zero_mul])
    have hj : 0 < j := Nat.pos_of_ne_zero fun hj => h.2.2 (by rw [hj,mul_zero])
    refine ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hi,?_⟩,mem_Icc.mpr ⟨hj,?_⟩⟩,rfl⟩
    · exact (Nat.le_mul_of_pos_right i hj).trans h.1.2
    · exact (Nat.le_div_iff_mul_le hi).mpr (by rw [mul_comm]; exact h.1.2)

noncomputable def inverseBilinear (N : ℕ) : ℂ :=
  ∑ i ∈ Icc 1 N.sqrt, normInverse K i *
    ∑ j ∈ Icc 1 N.sqrt, normInverse K j * ∑ k ∈ Icc 1 (N/(i*j)), normCount K k

theorem inversePartial_sqrt (N : ℕ) :
    inversePartial K N = 2 * inversePartial K N.sqrt - inverseBilinear K N := by
  have hs : ∑ n ∈ Icc 1 N, inversePrefix K N.sqrt n = inversePartial K N.sqrt := by
    simpa only [mul_one,inversePartial] using inversePrefix_sum K (Nat.sqrt_le_self N) (fun _ => 1)
  unfold inversePartial inverseBilinear
  rw [sum_congr rfl (fun n (hn : n ∈ Icc 1 N) => inversePrefix_reconstruct K
    ((mem_Icc.mp hn).2.trans_lt (Nat.lt_succ_sqrt' N))),sum_sub_distrib,← Finset.mul_sum,hs,
    inversePrefix_convolution_sum K (Nat.sqrt_le_self N)]
  refine congrArg (fun z => 2 * inversePartial K N.sqrt - z) (sum_congr rfl fun i hi => ?_)
  have hu : N.sqrt ≤ N/i := (Nat.le_div_iff_mul_le (mem_Icc.mp hi).1).mpr
    ((Nat.mul_le_mul_left _ (mem_Icc.mp hi).2).trans (Nat.sqrt_le N))
  rw [inversePrefix_convolution_sum K hu]
  simp only [Nat.div_div_eq_div_mul]

end FormalDerivativeRiemann.Dedekind
