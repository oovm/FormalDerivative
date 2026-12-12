import FormalDerivativeRiemann.DedekindLogWeight

/-!
# 将基本锥展开到整格

每个对数格点只取一个代表单位。扭群重数已由锥中的格点记录，不能再乘一次。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K] {J : (Ideal (𝓞 K))⁰}

theorem exists_logUnit (l : unitLattice K) :
    ∃ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = l.val := by
  obtain ⟨u, _, hu⟩ := l.property
  exact ⟨u.toMul, hu⟩

noncomputable def logUnit (l : unitLattice K) : (𝓞 K)ˣ :=
  (exists_logUnit l).choose

theorem logUnit_spec (l : unitLattice K) :
    logEmbedding K (Additive.ofMul (logUnit l)) = l.val :=
  (exists_logUnit l).choose_spec

theorem unit_preserves_archLattice (u : (𝓞 K)ˣ) {x : mixedSpace K}
    (hx : x ∈ idealLattice K (FractionalIdeal.mk0 K J)) :
    u • x ∈ idealLattice K (FractionalIdeal.mk0 K J) := by
  rw [mem_idealLattice] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(u.val : K) * y, ?_, by rw [map_mul, unitSMul_smul]⟩
  exact (FractionalIdeal.mk0 K J : Submodule (𝓞 K) K).smul_mem u.val hy

noncomputable def unfoldCone (p : idealSet K J × unitLattice K) : ArchLattice K J :=
  ⟨logUnit p.2 • p.1.val, unit_preserves_archLattice _ p.1.property.2⟩

theorem unfoldCone_norm (a : idealSet K J) (l : unitLattice K) :
    mixedEmbedding.norm (unfoldCone (a, l)).val = mixedEmbedding.norm a.val :=
  norm_unit_smul _ _

theorem unfoldCone_log (a : idealSet K J) (l : unitLattice K) :
    logMap (unfoldCone (a, l)).val = l.val + logMap a.val := by
  change logMap (logUnit l • a.val) = _
  rw [logMap_unit_smul _ a.property.1.2, logUnit_spec]

theorem unfoldCone_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (unfoldCone (J := J)) := by
  rintro ⟨a, l⟩ ⟨b, m⟩ he
  have h : logUnit l • a.val = logUnit m • b.val := congrArg Subtype.val he
  have hab : ((logUnit m)⁻¹ * logUnit l) • a.val = b.val := by
    rw [mul_smul, h, inv_smul_smul]
  have ht := (unit_smul_mem_iff_mem_torsion a.property.1 ((logUnit m)⁻¹ * logUnit l)).mp
    (hab.symm ▸ b.property.1)
  have heq : logMap b.val = logMap a.val := by
    rw [← hab, logMap_torsion_smul _ ht]
  have hlog := congrArg (fun x : ArchLattice K J => logMap x.val) he
  simp only [unfoldCone_log, heq] at hlog
  have hl : l = m := Subtype.ext (add_right_cancel hlog)
  subst m
  have ha : a = b := Subtype.ext (MulAction.injective (logUnit l) h)
  rw [ha]

theorem mem_range_unfoldCone (x : ArchLattice K J) (hx : mixedEmbedding.norm x.val ≠ 0) :
    x ∈ Set.range (unfoldCone (J := J)) := by
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hx
  let l : unitLattice K := ⟨logEmbedding K (Additive.ofMul u⁻¹), ⟨Additive.ofMul u⁻¹, trivial, rfl⟩⟩
  have he : l.val + logMap (u • x.val) = logMap x.val := by
    change logEmbedding K (Additive.ofMul u⁻¹) + logMap (u • x.val) = _
    rw [← logMap_unit_smul _ hu.2, inv_smul_smul]
  have hn : mixedEmbedding.norm ((logUnit l)⁻¹ • x.val) ≠ 0 := by
    rw [norm_unit_smul]
    exact hx
  have hlog : logMap ((logUnit l)⁻¹ • x.val) = logMap (u • x.val) := by
    apply add_left_cancel (a := l.val)
    rw [he, ← logUnit_spec l, ← logMap_unit_smul _ hn, smul_inv_smul]
  have hc : (logUnit l)⁻¹ • x.val ∈ fundamentalCone K := by
    refine ⟨?_, hn⟩
    rw [Set.mem_preimage, hlog]
    exact hu.1
  let a : idealSet K J := ⟨_, hc, unit_preserves_archLattice _ x.property⟩
  refine ⟨(a,l), Subtype.ext ?_⟩
  exact smul_inv_smul (logUnit l) x.val

end FormalDerivativeRiemann.Dedekind
