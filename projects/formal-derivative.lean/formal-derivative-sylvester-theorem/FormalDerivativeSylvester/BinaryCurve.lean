import FormalDerivativeSylvester.FunctionFieldContract
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.NumberTheory.FunctionField

/-!
# A binary function field without finite degree-one places

The affine equation is y² + y = t³ + t + 1. The rank-two basis computes
the extension degree, bounds the units, and counts the two residue fields.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial RatFunc
noncomputable section
namespace FormalDerivativeSylvester.BinaryCurve
abbrev k := ZMod 2
abbrev B := k[X]
abbrev W : WeierstrassCurve.Affine k := ⟨0, 0, 1, 1, 1⟩
abbrev A := W.CoordinateRing
abbrev K := FractionRing A
abbrev t : A := algebraMap B A X
abbrev y : A := AdjoinRoot.root W.polynomial

instance finiteBase : Module.Finite B A :=
  Module.Finite.of_basis (CoordinateRing.basis W)

theorem equation : y ^ 2 + y = t ^ 3 + t + 1 := by
  have h := AdjoinRoot.mk_self (f := W.polynomial)
  have hm : W.polynomial = X ^ 2 + X - C ((X : B) ^ 3 + X + 1) := by
    simp [WeierstrassCurve.Affine.polynomial]
  have h' := (congrArg (AdjoinRoot.mk W.polynomial) hm.symm).trans h
  rw [map_sub, map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h'
  apply sub_eq_zero.mp
  simpa only [t, y, AdjoinRoot.algebraMap_eq, map_add, map_pow, map_one] using h'

/-- Two lifts differ by a square-zero element; the linear term forces it to vanish. -/
theorem unramified : Algebra.FormallyUnramified B A := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro R _ _ I hI f g he
  apply AdjoinRoot.algHom_ext
  change f y = g y
  have hm : f y - g y ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun he y)
  have hs : (f y - g y)^2 = 0 := by
    rw [← Ideal.mem_bot, ← hI, pow_two, pow_two]
    exact Ideal.mul_mem_mul hm hm
  have hf := congrArg f equation
  have hg := congrArg g equation
  simp only [map_add, map_pow, map_one, t, AlgHom.commutes] at hf hg
  have h2 : (2 : R) = 0 := by
    have e : (1 : B) + 1 = 0 := CharTwo.add_self_eq_zero _
    rw [one_add_one_eq_two.symm]
    simpa only [map_add, map_one, map_zero] using congrArg (algebraMap B R) e
  apply sub_eq_zero.mp
  linear_combination hf - hg - hs - (f y * g y - g y ^ 2) * h2

instance dedekind : IsDedekindDomain A := by
  have := unramified
  exact IsDedekindDomain.of_formallyUnramified B A

theorem integers : IsIntegralClosure A B K := IsIntegralClosure.of_isIntegrallyClosed A B K

theorem degree_two : Module.finrank (RatFunc k) K = 2 := by
  rw [IsFractionRing.finrank_eq B (RatFunc k) A K,
    Module.finrank_eq_card_basis (CoordinateRing.basis W)]
  simp

theorem global_function_field : _root_.FunctionField k K :=
  Module.finite_of_finrank_pos (by rw [degree_two]; decide)


theorem two_zero : (1 : A) + 1 = 0 := by
  simpa only [map_add, map_one, map_zero] using
    congrArg (algebraMap B A) (CharTwo.add_self_eq_zero (1 : B))

theorem no_binary_quotient (J : Ideal A) : Nat.card (A ⧸ J) ≠ 2 := by
  intro h
  obtain ⟨a, b, hab', hab⟩ := Nat.card_eq_two_iff.mp h
  have : Nontrivial (A ⧸ J) := ⟨a, b, hab'⟩
  have all (z : A ⧸ J) : z = 0 ∨ z = 1 := by
    have pair (x : A ⧸ J) : x = a ∨ x = b := by
      have : x ∈ ({a,b} : Set (A ⧸ J)) := hab.symm ▸ Set.mem_univ x
      simpa using this
    have := pair z
    have := pair 0
    have := pair 1
    have h01 : (0 : A ⧸ J) ≠ 1 := zero_ne_one
    grind only
  have he := congrArg (Ideal.Quotient.mk J) equation
  have h2 := congrArg (Ideal.Quotient.mk J) two_zero
  simp only [map_add, map_pow, map_one, map_zero] at he h2
  rcases all (Ideal.Quotient.mk J t) with ht | ht <;>
    rcases all (Ideal.Quotient.mk J y) with hy | hy <;>
      simp [ht, hy, h2] at he

theorem norm_linear (f : B) (hd : f.natDegree = 1) :
    Ideal.absNorm (Ideal.span {algebraMap B A f}) = 4 := by
  have hf : f ≠ 0 := by intro he; simp [he] at hd
  have he : algebraMap B A f ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B A)).mpr hf
  have hr := finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) he
  rw [Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W), natDegree_pow, hd] at hr
  simp only [Fintype.card_fin, mul_one] at hr
  have := Module.finite_of_finrank_pos (by rw [hr]; decide :
    0 < Module.finrank k (A ⧸ Ideal.span {algebraMap B A f}))
  rw [Ideal.absNorm_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp he)]
  change Nat.card (A ⧸ Ideal.span {algebraMap B A f}) = 4
  rw [Module.natCard_eq_pow_finrank (K := k), hr]
  simp [k, Nat.card_eq_fintype_card, ZMod.card]

theorem prime_of_norm_four (J : Ideal A) (hj : Ideal.absNorm J = 4) : Prime J := by
  apply Irreducible.prime
  constructor
  · simp only [Ideal.isUnit_iff, ← Ideal.absNorm_eq_one_iff, hj]
    decide
  intro a b hab
  rw [hab, map_mul] at hj
  have hn (I : Ideal A) : Ideal.absNorm I ≠ 2 := by
    by_cases hz : I = ⊥
    · simp [hz]
    rw [Ideal.absNorm_of_ne_bot hz]
    exact no_binary_quotient I
  rw [Ideal.isUnit_iff, Ideal.isUnit_iff, ← Ideal.absNorm_eq_one_iff,
      ← Ideal.absNorm_eq_one_iff]
  have ha := hn a
  have hb := hn b
  by_contra! h
  have h1 : 3 ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by intro he; simp [he] at hj
    omega
  have h2 : 3 ≤ Ideal.absNorm b := by
    have : Ideal.absNorm b ≠ 0 := by intro he; simp [he] at hj
    omega
  have := Nat.mul_le_mul h1 h2
  omega

theorem unit_eq_one {z : A} (hz : IsUnit z) : z = 1 := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have hd := Polynomial.degree_eq_zero_of_isUnit (hz.map (Algebra.norm B))
  rw [CoordinateRing.degree_norm_smul_basis] at hd
  have hq : q = 0 := by
    by_contra hn
    have hle := (max_le_iff.mp hd.le).2
    rw [degree_eq_natDegree hn] at hle
    have hn' : (0 : WithBot ℕ) ≤ ↑q.natDegree := WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hl : (3 : WithBot ℕ) ≤ 2 • (↑q.natDegree : WithBot ℕ) + 3 := by
      simpa using add_le_add_left (nsmul_le_nsmul_right hn' 2) (3 : WithBot ℕ)
    exact (by decide : ¬ (3 : WithBot ℕ) ≤ 0) (hl.trans hle)
  subst q
  simp only [zero_smul, add_zero] at hz ⊢
  simp only [Algebra.smul_def, mul_one] at hz ⊢
  have hp := Polynomial.natDegree_eq_zero_of_isUnit (hz.map (Algebra.norm B))
  rw [Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W), natDegree_pow] at hp
  have he := eq_C_of_natDegree_eq_zero (p := p) (by simp at hp; omega)
  have cases : ∀ z : k, z = 0 ∨ z = 1 := by decide
  rcases cases (p.coeff 0) with h | h <;> rw [h] at he <;> simp [he] at hz ⊢

/-- In particular the constants did not enlarge to the field of order four. -/
theorem full_constants (z : K) (hz : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  have hi : IsIntegral k z := hz.isIntegral
  obtain ⟨u, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).mp hi.tower_top
  have hu : IsIntegral k u := isIntegral_algebraMap_iff.mp hi
  by_cases h : u = 0
  · exact ⟨0, by simp [h]⟩
  exact ⟨1, by simp [unit_eq_one (hu.isUnit h)]⟩

abbrev P : Ideal A := Ideal.span {t}
abbrev Q : Ideal A := Ideal.span {t + 1}
abbrev I : Ideal A := P * Q

theorem norm_P : Ideal.absNorm P = 4 := norm_linear X natDegree_X
theorem norm_Q : Ideal.absNorm Q = 4 := by
  simpa only [C_1, map_add, map_one] using norm_linear (X + C (1 : k)) (natDegree_X_add_C 1)

theorem prime_P : Prime P := prime_of_norm_four P norm_P
theorem prime_Q : Prime Q := prime_of_norm_four Q norm_Q

theorem distinct : P ≠ Q := by
  intro e
  have h : t + 1 ∈ P := e.symm ▸ (Ideal.subset_span (Set.mem_singleton (t + 1)) : t + 1 ∈ Q)
  have ht : t ∈ P := Ideal.subset_span (Set.mem_singleton _)
  have h1 : (1 : A) ∈ P := by simpa using P.sub_mem h ht
  exact prime_P.not_isUnit (Ideal.isUnit_iff.mpr ((Ideal.eq_top_iff_one (I := P)).mpr h1))

end FormalDerivativeSylvester.BinaryCurve
