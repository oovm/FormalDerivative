import FormalDerivativeCollatz.BoundaryLinear
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A rational approximation selects a time in a single block. The
target and initial phase are arbitrary real numbers. -/

namespace FormalDerivativeCollatz

open Real
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def binaryAngle : ℝ := log 3 / log 2

def RotationDenominator (q : ℕ) : Prop :=
  ∃ p : ℚ, p.den = q ∧ |binaryAngle - p| < 1/(q:ℝ)^2

theorem binaryAngle_irrational : Irrational binaryAngle := by
  unfold binaryAngle
  rw [← inv_div]
  exact irrational_log_two_over_three.inv

theorem RotationDenominator.pos {q : ℕ} (h : RotationDenominator q) : 0 < q := by
  obtain ⟨p,rfl,_⟩ := h
  exact p.pos

private theorem rational_mesh (p : ℚ) (j : ℤ) :
    ∃ i : ℕ, i < p.den ∧ ∃ z : ℤ, (i:ℤ)*p.num = j+z*p.den := by
  obtain ⟨a,b,he⟩ := p.isCoprime_num_den
  have hp : (0:ℤ) < p.den := by exact_mod_cast p.pos
  let t : ℤ := j*a % p.den
  have ht : 0 ≤ t := Int.emod_nonneg _ hp.ne'
  have hu : t < p.den := Int.emod_lt_of_pos _ hp
  refine ⟨t.toNat,by omega,-(j*b+(j*a/p.den)*p.num),?_⟩
  rw [Int.toNat_of_nonneg ht]
  unfold t
  rw [Int.emod_def]
  linear_combination j * he

theorem rotation_mesh_hit {q : ℕ} (hq : RotationDenominator q) (u θ : ℝ) :
    ∃ i < q, ∃ z : ℤ, |u+i*binaryAngle-θ-z| < 2/(q:ℝ) := by
  have hp := hq.pos
  obtain ⟨p,rfl,hp'⟩ := hq
  have hd : (0:ℝ) < p.den := by exact_mod_cast hp
  let j := ⌊(θ-u)*p.den⌋
  obtain ⟨i,hi,z,hz⟩ := rational_mesh p j
  refine ⟨i,hi,z,?_⟩
  have hze : (i:ℝ)*p.num = j+(z:ℝ)*p.den := by exact_mod_cast hz
  have hh : (i:ℝ)*(p:ℝ)*p.den = j+(z:ℝ)*p.den := by
    rw [Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hd.ne']
    exact hze
  have hf : |u+i*(p:ℝ)-θ-z| < 1/(p.den:ℝ) := by
    rw [lt_div_iff₀ hd,← abs_of_pos hd,← abs_mul,abs_lt]
    have h₁ : (j:ℝ) ≤ (θ-u)*p.den := Int.floor_le _
    have h₂ : (θ-u)*p.den < (j:ℝ)+1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have he : |(i:ℝ)*(binaryAngle-p)| < 1/(p.den:ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (p.den:ℝ)*|binaryAngle-p| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (abs_nonneg _)
      _ < (p.den:ℝ)*(1/(p.den:ℝ)^2) := mul_lt_mul_of_pos_left hp' hd
      _ = _ := by field_simp
  rw [abs_lt] at hf he ⊢
  simp only [div_eq_mul_inv] at hf he ⊢
  constructor <;> linarith

theorem rotation_denominators_unbounded (B : ℕ) :
    ∃ q > B, RotationDenominator q := by
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational binaryAngle_irrational
  by_contra! h
  let f : ℚ → ℤ × ℕ := fun p => (p.num,p.den)
  obtain ⟨L,hL⟩ := exists_nat_gt ((|binaryAngle|+1)*B)
  have hs : {p : ℚ | |binaryAngle - p| < 1/(p.den:ℝ)^2} ⊆
      f ⁻¹' (Set.Icc (-(L:ℤ)) L ×ˢ Set.Iic B) := by
    intro p hp
    change |binaryAngle - p| < 1/(p.den:ℝ)^2 at hp
    have hb : p.den ≤ B := le_of_not_gt (fun he => h p.den he ⟨p,rfl,hp⟩)
    have hd : (1:ℝ) ≤ p.den := by exact_mod_cast p.pos
    have hw : |binaryAngle - p| < 1 := hp.trans_le (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (one_le_pow₀ hd) |>.trans (by norm_num))
    have hu : |(p:ℝ)| ≤ |binaryAngle|+1 := by
      rw [abs_le]
      rw [abs_lt] at hw
      constructor <;> linarith [le_abs_self binaryAngle,neg_le_abs binaryAngle]
    have hn : |(p.num:ℝ)| < L := by
      have he : (p.num:ℝ) = (p:ℝ)*p.den := by
        rw [Rat.cast_def,div_mul_cancel₀ _ (by linarith)]
      rw [he,abs_mul,abs_of_pos (by linarith : (0:ℝ) < p.den)]
      exact lt_of_le_of_lt (mul_le_mul hu (by exact_mod_cast hb) (by positivity) (by positivity)) hL
    rw [abs_lt] at hn
    exact ⟨⟨by change -(L:ℤ) ≤ p.num; exact_mod_cast hn.1.le,
      by change p.num ≤ (L:ℤ); exact_mod_cast hn.2.le⟩,hb⟩
  have hi : Function.Injective f := by
    intro p q he
    have hn : p.num = q.num := congrArg Prod.fst he
    have hd : p.den = q.den := congrArg Prod.snd he
    exact Rat.ext hn hd
  exact hinf (((Set.finite_Icc _ _).prod (Set.finite_Iic _)).preimage hi.injOn |>.subset hs)

end FormalDerivativeCollatz
