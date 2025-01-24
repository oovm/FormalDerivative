import FormalDerivativeSchanuel.RatFuncDifferential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Order.Zorn

/-!
# 导子沿域扩张的延拓（特征零）

设 `E → K` 是特征零的域扩张，`δ` 是 `E` 上的导子。本文件证明 `δ` 可延拓为 `K` 上的导子。

证明结构（Zorn）：

* `Ext K δ`：部分延拓 = 中间域 `L`（`E ≤ L ≤ K`）连同其上的导子，且在 `E` 上与 `δ` 一致；
* 链的上界：链的中间域取上确界，导子由该链逐点粘合（`chainFun`）；
* 极大性：若极大延拓的域不是 `⊤`，取 `α` 不在其中。
  * `α` 在 `L` 上代数：有限维扩张上的导子由 `Differential.differentialFiniteDimensional` 给出；
  * `α` 在 `L` 上超越：`L⟮α⟯ ≃ L(T)`，用 `RatFuncDiff.ratFuncDerivation` 给出。
  两者都与极大性矛盾。
-/

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace FormalDerivativeSchanuel

namespace DerivationExtension

open scoped IntermediateField.algebraAdjoinAdjoin

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-! ## 部分延拓与偏序 -/

/-- 部分延拓：中间域 `L`（`E ≤ L ≤ K`）、`L` 上的导子，以及在 `E` 上与 `δ` 一致。 -/
structure Ext (K : Type*) [Field K] [Algebra E K] (δ : Derivation ℤ E E) where
  /-- 承载域 -/
  carrier : IntermediateField E K
  /-- 承载域上的导子 -/
  deriv : Derivation ℤ carrier carrier
  /-- 在 `E` 上与 `δ` 一致 -/
  agrees : ∀ z : E, deriv (algebraMap E carrier z) = algebraMap E carrier (δ z)

namespace Ext

variable {δ : Derivation ℤ E E}

/-- 延拓关系：`q` 的域包含 `p` 的域，且 `q` 的导子在 `p` 的域上与 `p` 的导子一致。 -/
def Le (p q : Ext K δ) : Prop :=
  ∃ h : p.carrier ≤ q.carrier,
    ∀ z : p.carrier, ((q.deriv ⟨z.1, h z.2⟩ : q.carrier) : K) = ((p.deriv z : p.carrier) : K)

instance : LE (Ext K δ) := ⟨Le⟩

/-- 同一个元素在两个成员的域中：导子取值一致。 -/
theorem val_agrees_of_le {p q : Ext K δ} (h : p ≤ q) (z : p.carrier) :
    ((q.deriv ⟨z.1, h.1 z.2⟩ : q.carrier) : K) = ((p.deriv z : p.carrier) : K) :=
  h.2 z

theorem le_refl (p : Ext K δ) : p ≤ p := by
  refine ⟨le_rfl, fun z => ?_⟩
  rfl

theorem le_trans {p q r : Ext K δ} (hpq : p ≤ q) (hqr : q ≤ r) : p ≤ r := by
  obtain ⟨h1, H1⟩ := hpq
  obtain ⟨h2, H2⟩ := hqr
  refine ⟨h1.trans h2, fun z => ?_⟩
  calc ((r.deriv ⟨z.1, (h1.trans h2) z.2⟩ : r.carrier) : K)
      = ((r.deriv ⟨↑(⟨z.1, h1 z.2⟩ : q.carrier), h2 (h1 z.2)⟩ : r.carrier) : K) := by
        congr 1
    _ = ((q.deriv ⟨z.1, h1 z.2⟩ : q.carrier) : K) := H2 ⟨z.1, h1 z.2⟩
    _ = ((p.deriv z : p.carrier) : K) := H1 z

instance : Preorder (Ext K δ) where
  le p q := Le p q
  lt p q := Le p q ∧ ¬ Le q p
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

/-- 沿环等价搬运导子。 -/
def transportDeriv {X Y : Type*} [Field X] [Field Y] (e : X ≃+* Y) (d : Derivation ℤ Y Y) :
    Derivation ℤ X X where
  toFun x := e.symm (d (e x))
  map_add' x y := by simp only [map_add]
  map_smul' n x := by
    let F : X →+ X :=
      { toFun := fun x => e.symm (d (e x))
        map_zero' := by simp
        map_add' := by simp }
    exact AddMonoidHom.map_zsmul F n x
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show e.symm (d (e (x * y))) = x * e.symm (d (e y)) + y * e.symm (d (e x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- 基础部分延拓：域为 `E` 本身，导子取 `δ`。 -/
def base (δ : Derivation ℤ E E) : Ext K δ where
  carrier := ⊥
  deriv := transportDeriv ((IntermediateField.botEquiv E K).toRingEquiv) δ
  agrees := fun z => by
    show (IntermediateField.botEquiv E K).symm
        (δ ((IntermediateField.botEquiv E K) (algebraMap E ↥(⊥ : IntermediateField E K) z))) =
      algebraMap E ↥(⊥ : IntermediateField E K) (δ z)
    have h : (IntermediateField.botEquiv E K) (algebraMap E ↥(⊥ : IntermediateField E K) z) = z := by
      simp
    rw [h]
    simp

@[simp]
theorem base_carrier (δ : Derivation ℤ E E) : (base (K := K) δ).carrier = ⊥ := rfl

/-- 落在链的上确界里，就落在链的某个成员里。 -/
theorem exists_mem_of_mem_iSup {c : Set (Ext K δ)} (hc : IsChain (· ≤ ·) c) (p₀ : ↥c) {x : K}
    (hx : x ∈ ⨆ p : ↥c, p.1.carrier) : ∃ p : ↥c, x ∈ p.1.carrier := by
  classical
  have key : ∀ s : Finset ↥c, ∃ j : ↥c, s.sup (fun i => i.1.carrier) ≤ j.1.carrier := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨p₀, bot_le⟩
    | insert a s ha ih =>
      obtain ⟨j, hj⟩ := ih
      rcases eq_or_ne a.1 j.1 with heq | hne
      · have hcar : ((a.1).carrier : IntermediateField E K) = j.1.carrier := by rw [heq]
        exact ⟨j, by rw [Finset.sup_insert, hcar]; exact sup_le le_rfl hj⟩
      · rcases hc a.2 j.2 hne with h | h
        · exact ⟨j, by rw [Finset.sup_insert]; exact sup_le h.1 hj⟩
        · exact ⟨a, by rw [Finset.sup_insert]; exact sup_le le_rfl (hj.trans h.1)⟩
  obtain ⟨s, hs⟩ :=
    IntermediateField.exists_finset_of_mem_iSup (f := fun p : ↥c => p.1.carrier) hx
  obtain ⟨j, hj⟩ := key s
  rw [← Finset.sup_eq_iSup] at hs
  exact ⟨j, hj hs⟩

section Chain

variable {c : Set (Ext K δ)}

/-- 同一元素在两个成员的域中：导子取值一致。 -/
theorem val_agrees (hc : IsChain (· ≤ ·) c) {p q : ↥c} {x : K}
    (hp : x ∈ p.1.carrier) (hq : x ∈ q.1.carrier) :
    ((p.1.deriv ⟨x, hp⟩ : p.1.carrier) : K) = ((q.1.deriv ⟨x, hq⟩ : q.1.carrier) : K) := by
  rcases eq_or_ne p q with heq | hne
  · subst heq
    rfl
  · rcases hc p.2 q.2 (fun h => hne (Subtype.ext h)) with h | h
    · exact (h.2 ⟨x, hp⟩).symm
    · exact h.2 ⟨x, hq⟩

variable (hc : IsChain (· ≤ ·) c) (p₀ : ↥c)

/-- 链上确界中的元素所在的成员（任取一个）。 -/
noncomputable def chainIndex (x : ↥(⨆ p : ↥c, p.1.carrier)) : ↥c :=
  Classical.choose (exists_mem_of_mem_iSup hc p₀ x.2)

theorem chainIndex_mem (x : ↥(⨆ p : ↥c, p.1.carrier)) :
    x.1 ∈ (chainIndex hc p₀ x).1.carrier :=
  Classical.choose_spec (exists_mem_of_mem_iSup hc p₀ x.2)

/-- 链上确界上的候选导数：任取包含该元素的成员取值。 -/
noncomputable def chainFun (x : ↥(⨆ p : ↥c, p.1.carrier)) : ↥(⨆ p : ↥c, p.1.carrier) :=
  ⟨((chainIndex hc p₀ x).1.deriv ⟨x.1, chainIndex_mem hc p₀ x⟩ : (chainIndex hc p₀ x).1.carrier),
    le_iSup (fun p : ↥c => p.1.carrier) (chainIndex hc p₀ x)
      ((chainIndex hc p₀ x).1.deriv ⟨x.1, chainIndex_mem hc p₀ x⟩ :
        (chainIndex hc p₀ x).1.carrier).2⟩

/-- 取值与所选的成员无关。 -/
theorem chainFun_val (x : ↥(⨆ p : ↥c, p.1.carrier)) (p : ↥c) (hp : x.1 ∈ p.1.carrier) :
    ((chainFun hc p₀ x : ↥(⨆ p : ↥c, p.1.carrier)) : K) =
      ((p.1.deriv ⟨x.1, hp⟩ : p.1.carrier) : K) :=
  val_agrees hc (chainIndex_mem hc p₀ x) hp

/-- 两个元素落在同一个成员里。 -/
theorem exists_common (hc : IsChain (· ≤ ·) c) (p₀ : ↥c)
    (x y : ↥(⨆ p : ↥c, p.1.carrier)) :
    ∃ j : ↥c, x.1 ∈ j.1.carrier ∧ y.1 ∈ j.1.carrier := by
  rcases eq_or_ne (chainIndex hc p₀ x) (chainIndex hc p₀ y) with heq | hne
  · refine ⟨chainIndex hc p₀ x, chainIndex_mem hc p₀ x, ?_⟩
    rw [heq]
    exact chainIndex_mem hc p₀ y
  · rcases hc (chainIndex hc p₀ x).2 (chainIndex hc p₀ y).2
      (fun h => hne (Subtype.ext h)) with h | h
    · exact ⟨chainIndex hc p₀ y, h.1 (chainIndex_mem hc p₀ x), chainIndex_mem hc p₀ y⟩
    · exact ⟨chainIndex hc p₀ x, chainIndex_mem hc p₀ x, h.1 (chainIndex_mem hc p₀ y)⟩

theorem chainFun_zero : chainFun hc p₀ 0 = 0 := by
  apply Subtype.ext
  rw [chainFun_val hc p₀ 0 p₀ (p₀.1.carrier.zero_mem)]
  show ((p₀.1.deriv (0 : p₀.1.carrier) : p₀.1.carrier) : K) = (0 : K)
  rw [map_zero]
  rfl

theorem chainFun_one : chainFun hc p₀ 1 = 0 := by
  apply Subtype.ext
  rw [chainFun_val hc p₀ 1 p₀ (p₀.1.carrier.one_mem)]
  show ((p₀.1.deriv (1 : p₀.1.carrier) : p₀.1.carrier) : K) = (0 : K)
  rw [Derivation.map_one_eq_zero]
  rfl

theorem chainFun_add (x y : ↥(⨆ p : ↥c, p.1.carrier)) :
    chainFun hc p₀ (x + y) = chainFun hc p₀ x + chainFun hc p₀ y := by
  obtain ⟨j, hx, hy⟩ := exists_common hc p₀ x y
  have hxy : (x + y).1 ∈ j.1.carrier := by
    show x.1 + y.1 ∈ j.1.carrier
    exact add_mem hx hy
  apply Subtype.ext
  rw [show ((chainFun hc p₀ x + chainFun hc p₀ y : ↥(⨆ p : ↥c, p.1.carrier)) : K) =
      ((chainFun hc p₀ x : ↥(⨆ p : ↥c, p.1.carrier)) : K) +
        ((chainFun hc p₀ y : ↥(⨆ p : ↥c, p.1.carrier)) : K) from rfl]
  rw [chainFun_val hc p₀ (x + y) j hxy, chainFun_val hc p₀ x j hx, chainFun_val hc p₀ y j hy]
  have hsplit : (⟨(x + y).1, hxy⟩ : j.1.carrier) = ⟨x.1, hx⟩ + ⟨y.1, hy⟩ := by
    ext
    rfl
  rw [hsplit, map_add]
  rfl

theorem chainFun_mul (x y : ↥(⨆ p : ↥c, p.1.carrier)) :
    chainFun hc p₀ (x * y) = x * chainFun hc p₀ y + y * chainFun hc p₀ x := by
  obtain ⟨j, hx, hy⟩ := exists_common hc p₀ x y
  have hxy : (x * y).1 ∈ j.1.carrier := by
    show x.1 * y.1 ∈ j.1.carrier
    exact mul_mem hx hy
  apply Subtype.ext
  rw [show ((x * chainFun hc p₀ y + y * chainFun hc p₀ x :
        ↥(⨆ p : ↥c, p.1.carrier)) : K) =
      x.1 * ((chainFun hc p₀ y : ↥(⨆ p : ↥c, p.1.carrier)) : K) +
        y.1 * ((chainFun hc p₀ x : ↥(⨆ p : ↥c, p.1.carrier)) : K) from rfl]
  rw [chainFun_val hc p₀ (x * y) j hxy, chainFun_val hc p₀ y j hy, chainFun_val hc p₀ x j hx]
  have hsplit : (⟨(x * y).1, hxy⟩ : j.1.carrier) = ⟨x.1, hx⟩ * ⟨y.1, hy⟩ := by
    ext
    rfl
  rw [hsplit, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rfl

/-- 链上确界上的导子。 -/
noncomputable def chainDeriv :
    Derivation ℤ ↥(⨆ p : ↥c, p.1.carrier) ↥(⨆ p : ↥c, p.1.carrier) where
  toFun := chainFun hc p₀
  map_add' := chainFun_add hc p₀
  map_smul' n x := by
    let F : ↥(⨆ p : ↥c, p.1.carrier) →+ ↥(⨆ p : ↥c, p.1.carrier) :=
      { toFun := chainFun hc p₀
        map_zero' := chainFun_zero hc p₀
        map_add' := chainFun_add hc p₀ }
    exact AddMonoidHom.map_zsmul F n x
  map_one_eq_zero' := chainFun_one hc p₀
  leibniz' := chainFun_mul hc p₀

theorem chainDeriv_agrees (z : E) :
    chainDeriv hc p₀ (algebraMap E ↥(⨆ p : ↥c, p.1.carrier) z) =
      algebraMap E ↥(⨆ p : ↥c, p.1.carrier) (δ z) := by
  apply Subtype.ext
  show ((chainFun hc p₀ (algebraMap E ↥(⨆ p : ↥c, p.1.carrier) z) :
      ↥(⨆ p : ↥c, p.1.carrier)) : K) =
    ((algebraMap E ↥(⨆ p : ↥c, p.1.carrier) (δ z) : ↥(⨆ p : ↥c, p.1.carrier)) : K)
  rw [chainFun_val hc p₀ _ p₀ (p₀.1.carrier.algebraMap_mem z)]
  have hcoe : (⟨(algebraMap E ↥(⨆ p : ↥c, p.1.carrier) z : ↥(⨆ p : ↥c, p.1.carrier)).1,
      p₀.1.carrier.algebraMap_mem z⟩ : p₀.1.carrier) = algebraMap E p₀.1.carrier z := rfl
  rw [hcoe, p₀.1.agrees z]
  rfl

/-- 链的上界。 -/
noncomputable def chainExt : Ext K δ where
  carrier := ⨆ p : ↥c, p.1.carrier
  deriv := chainDeriv hc p₀
  agrees := chainDeriv_agrees hc p₀

theorem le_chainExt (p : ↥c) : p.1 ≤ chainExt hc p₀ := by
  refine ⟨le_iSup (fun p : ↥c => p.1.carrier) p, fun z => ?_⟩
  exact chainFun_val hc p₀ ⟨z.1, le_iSup (fun p : ↥c => p.1.carrier) p z.2⟩ p z.2

end Chain

/-! ## 单步延拓 -/

variable {δ : Derivation ℤ E E}

/-- 在 `↥m.carrier` 上添加 `α` 得到的中间域。 -/
abbrev adjoinOne (m : Ext K δ) (α : K) : IntermediateField ↥m.carrier K :=
  IntermediateField.adjoin ↥m.carrier ({α} : Set K)

/-- 有限维扩张上的导子：`Differential.differentialFiniteDimensional`。 -/
@[irreducible] noncomputable def diffPair (F L : Type*) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Differential F] [CharZero F] :
    {_a : Differential L // DifferentialAlgebra F L} :=
  ⟨Differential.differentialFiniteDimensional (F := F) (K := L),
    Differential.differentialAlgebraFiniteDimensional (F := F) (K := L)⟩

/-- 单步延拓：导子可延拓到 `↥m.carrier⟮α⟯`，且仍与 `δ` 相容。 -/
theorem exists_step_deriv [CharZero K] (m : Ext K δ) (α : K) :
    ∃ d : Derivation ℤ ↥(adjoinOne m α) ↥(adjoinOne m α),
      (∀ w : ↥m.carrier, d (algebraMap ↥m.carrier ↥(adjoinOne m α) w) =
        algebraMap ↥m.carrier ↥(adjoinOne m α) (m.deriv w)) ∧
      (∀ z : E, d (algebraMap E ↥(adjoinOne m α) z) =
        algebraMap E ↥(adjoinOne m α) (δ z)) := by
  classical
  letI hDiffM : Differential ↥m.carrier := ⟨m.deriv⟩
  have hmderiv : ∀ w : ↥m.carrier, Differential.deriv (R := ↥m.carrier) w = m.deriv w :=
    fun w => rfl
  by_cases halg : IsAlgebraic ↥m.carrier α
  · haveI hInt : IsIntegral ↥m.carrier α := halg.isIntegral
    haveI hFin : FiniteDimensional ↥m.carrier ↥(adjoinOne m α) :=
      IntermediateField.adjoin.finiteDimensional hInt
    letI hDiffA : Differential ↥(adjoinOne m α) :=
      Differential.differentialFiniteDimensional (F := ↥m.carrier) (K := ↥(adjoinOne m α))
    haveI hDA : DifferentialAlgebra ↥m.carrier ↥(adjoinOne m α) :=
      Differential.differentialAlgebraFiniteDimensional (F := ↥m.carrier) (K := ↥(adjoinOne m α))
    refine ⟨Differential.deriv (R := ↥(adjoinOne m α)), fun w => ?_, fun z => ?_⟩
    · show Differential.deriv (algebraMap ↥m.carrier ↥(adjoinOne m α) w) =
        algebraMap ↥m.carrier ↥(adjoinOne m α) (m.deriv w)
      rw [DifferentialAlgebra.deriv_algebraMap, hmderiv]
    · have h1 : (algebraMap E ↥(adjoinOne m α) z) =
          algebraMap ↥m.carrier ↥(adjoinOne m α) (algebraMap E ↥m.carrier z) := rfl
      rw [h1]
      show Differential.deriv (algebraMap ↥m.carrier ↥(adjoinOne m α) (algebraMap E ↥m.carrier z)) =
        algebraMap E ↥(adjoinOne m α) (δ z)
      rw [DifferentialAlgebra.deriv_algebraMap, hmderiv, m.agrees z]
      rfl
  · have htr : Transcendental ↥m.carrier α := halg
    let e := RatFunc.algEquivOfTranscendental (K := ↥m.carrier) α htr
    let rf : RatFunc ↥m.carrier → RatFunc ↥m.carrier :=
      fun x => RatFuncDiff.ratFuncDerivation m.deriv x
    have hrfadd : ∀ a b, rf (a + b) = rf a + rf b := fun a b => map_add _ a b
    have hrfzero : rf 0 = 0 := map_zero _
    have hrfone : rf 1 = 0 := Derivation.map_one_eq_zero _
    have hrfmul : ∀ a b, rf (a * b) = a • rf b + b • rf a := fun a b => Derivation.leibniz _ a b
    have hrfalg : ∀ w : ↥m.carrier,
        rf (algebraMap ↥m.carrier (RatFunc ↥m.carrier) w) =
          algebraMap ↥m.carrier (RatFunc ↥m.carrier) (m.deriv w) :=
      fun w => RatFuncDiff.ratFuncDerivation_algebraMap m.deriv w
    let d : Derivation ℤ ↥(adjoinOne m α) ↥(adjoinOne m α) :=
      { toFun := fun x => e (rf (e.symm x))
        map_add' := by
          intro a b
          show e (rf (e.symm (a + b))) = e (rf (e.symm a)) + e (rf (e.symm b))
          rw [map_add, hrfadd, map_add]
        map_smul' := by
          intro n a
          let F : ↥(adjoinOne m α) →+ ↥(adjoinOne m α) :=
            { toFun := fun x => e (rf (e.symm x))
              map_zero' := by
                show e (rf (e.symm 0)) = 0
                rw [map_zero, hrfzero, map_zero]
              map_add' := by
                intro a b
                show e (rf (e.symm (a + b))) = e (rf (e.symm a)) + e (rf (e.symm b))
                rw [map_add, hrfadd, map_add] }
          exact AddMonoidHom.map_zsmul F n a
        map_one_eq_zero' := by
          show e (rf (e.symm 1)) = 0
          rw [map_one, hrfone, map_zero]
        leibniz' := by
          intro a b
          show e (rf (e.symm (a * b))) = a * e (rf (e.symm b)) + b * e (rf (e.symm a))
          rw [map_mul, hrfmul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
            AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }
    refine ⟨d, fun w => ?_, fun z => ?_⟩
    · show e (rf (e.symm (algebraMap ↥m.carrier ↥(adjoinOne m α) w))) =
        algebraMap ↥m.carrier ↥(adjoinOne m α) (m.deriv w)
      rw [AlgEquiv.commutes, hrfalg, AlgEquiv.commutes]
    · have h1 : (algebraMap E ↥(adjoinOne m α) z) =
          algebraMap ↥m.carrier ↥(adjoinOne m α) (algebraMap E ↥m.carrier z) := rfl
      rw [h1]
      show e (rf (e.symm (algebraMap ↥m.carrier ↥(adjoinOne m α) (algebraMap E ↥m.carrier z)))) =
        algebraMap E ↥(adjoinOne m α) (δ z)
      rw [AlgEquiv.commutes, hrfalg, m.agrees z, AlgEquiv.commutes]
      rfl

/-- 单步延拓：存在包含 `α` 的更大延拓。 -/
theorem exists_succ [CharZero K] (m : Ext K δ) (α : K) :
    ∃ q : Ext K δ, m ≤ q ∧ α ∈ q.carrier := by
  classical
  obtain ⟨d, hdm, hdE⟩ := exists_step_deriv (δ := δ) m α
  let dq : Derivation ℤ ↥((adjoinOne m α).restrictScalars E)
      ↥((adjoinOne m α).restrictScalars E) :=
    transportDeriv (RingEquiv.refl ↥(adjoinOne m α)) d
  have hle : m.carrier ≤ (adjoinOne m α).restrictScalars E := by
    intro x hx
    have h := IntermediateField.algebraMap_mem (adjoinOne m α) (⟨x, hx⟩ : ↥m.carrier)
    simpa using h
  refine ⟨⟨(adjoinOne m α).restrictScalars E, dq, ?_⟩, ⟨hle, ?_⟩, ?_⟩
  · intro z
    apply Subtype.ext
    show ((dq (algebraMap E ↥((adjoinOne m α).restrictScalars E) z) :
        ↥((adjoinOne m α).restrictScalars E)) : K) =
      ((algebraMap E ↥((adjoinOne m α).restrictScalars E) (δ z) :
        ↥((adjoinOne m α).restrictScalars E)) : K)
    rw [show ((dq (algebraMap E ↥((adjoinOne m α).restrictScalars E) z) :
        ↥((adjoinOne m α).restrictScalars E)) : K) =
      ((d (algebraMap E ↥(adjoinOne m α) z) : ↥(adjoinOne m α)) : K) from rfl]
    rw [hdE z]
    rfl
  · intro z
    show ((dq ⟨z.1, hle z.2⟩ : ↥((adjoinOne m α).restrictScalars E)) : K) =
      ((m.deriv z : m.carrier) : K)
    rw [show ((dq ⟨z.1, hle z.2⟩ : ↥((adjoinOne m α).restrictScalars E)) : K) =
      ((d ⟨z.1, hle z.2⟩ : ↥(adjoinOne m α)) : K) from rfl]
    rw [show (⟨z.1, hle z.2⟩ : ↥(adjoinOne m α)) =
      algebraMap ↥m.carrier ↥(adjoinOne m α) z from Subtype.ext rfl]
    rw [hdm z]
    rfl
  · have h := IntermediateField.subset_adjoin ↥m.carrier ({α} : Set K) (Set.mem_singleton α)
    simpa using h

/-! ## Zorn 与主定理 -/

/-- 链有上界。 -/
theorem bddAbove_of_chain {c : Set (Ext K δ)} (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  classical
  rcases c.eq_empty_or_nonempty with hem | hne
  · subst hem
    exact ⟨base δ, by simp⟩
  · let p₀ : ↥c := ⟨Classical.choose hne, Classical.choose_spec hne⟩
    exact ⟨chainExt hc p₀, fun p hp => le_chainExt hc p₀ ⟨p, hp⟩⟩

/-- 极大的部分延拓存在。 -/
theorem exists_maximal_ext (δ : Derivation ℤ E E) :
    ∃ m : Ext K δ, ∀ q : Ext K δ, m ≤ q → q ≤ m := by
  obtain ⟨m, hm⟩ := zorn_le (α := Ext K δ) (fun c hc => bddAbove_of_chain hc)
  exact ⟨m, fun q hq => hm hq⟩

/-- **导子延拓（`ℤ`-形式）**：特征零域扩张上，导子总能延拓。 -/
theorem exists_derivation_extension_z [CharZero K] (δ : Derivation ℤ E E) :
    ∃ d : Derivation ℤ K K, ∀ z : E, d (algebraMap E K z) = algebraMap E K (δ z) := by
  classical
  obtain ⟨m, hm⟩ := exists_maximal_ext (K := K) δ
  have htop : m.carrier = ⊤ := by
    by_contra hne
    obtain ⟨α, hα⟩ : ∃ α : K, α ∉ m.carrier := by
      by_contra h
      push Not at h
      exact hne (top_le_iff.mp fun x _ => h x)
    obtain ⟨q, hmq, hαq⟩ := exists_succ (δ := δ) m α
    exact hα ((hm q hmq).1 hαq)
  let f : ↥m.carrier ≃ₐ[E] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  refine ⟨transportDeriv f.symm.toRingEquiv m.deriv, fun z => ?_⟩
  show f (m.deriv (f.symm (algebraMap E K z))) = algebraMap E K (δ z)
  have hsymm : f.symm (algebraMap E K z) = algebraMap E ↥m.carrier z := by
    rw [← AlgEquiv.commutes f z, AlgEquiv.symm_apply_apply]
  rw [hsymm, m.agrees z]
  exact AlgEquiv.commutes f (δ z)

end Ext

/-- 导子杀死基域的像。 -/
theorem derivation_algebraMap_eq_zero {F X : Type*} [Field F] [Field X] [Algebra F X]
    (d : Derivation F X X) (a : F) : d (algebraMap F X a) = 0 := by
  have h1 : algebraMap F X a = a • (1 : X) := by rw [Algebra.smul_def, mul_one]
  have h2 : d (a • (1 : X)) = a • d 1 := map_smul (d : X →ₗ[F] X) a 1
  rw [h1, h2, Derivation.map_one_eq_zero, smul_zero]

/-- 把杀死基域像的 `ℤ`-导子重装为 `F`-导子。 -/
def derivationOfKills {F X : Type*} [Field F] [Field X] [Algebra F X]
    (d : Derivation ℤ X X) (h : ∀ a : F, d (algebraMap F X a) = 0) : Derivation F X X where
  toFun := d
  map_add' := d.map_add
  map_smul' := fun a x => by
    have hx : a • x = algebraMap F X a * x := by rw [Algebra.smul_def]
    rw [hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h a, mul_zero, add_zero]
    rw [Algebra.smul_def, RingHom.id_apply]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

/-- **导子延拓**：特征零下，`F`-导子沿域扩张 `E → K` 延拓。 -/
theorem exists_derivation_extension [CharZero K] {F : Type*} [Field F] [CharZero F]
    [Algebra F E] [Algebra F K] [IsScalarTower F E K] (δ : Derivation F E E) :
    ∃ d : Derivation F K K, ∀ z : E, d (algebraMap E K z) = algebraMap E K (δ z) := by
  obtain ⟨dZ, hdZ⟩ := Ext.exists_derivation_extension_z (K := K) (δ := δ.restrictScalars ℤ)
  have hkill : ∀ a : F, dZ (algebraMap F K a) = 0 := by
    intro a
    have hcoe : algebraMap F K a = algebraMap E K (algebraMap F E a) :=
      IsScalarTower.algebraMap_apply F E K a
    have hzero : (Derivation.restrictScalars ℤ δ) (algebraMap F E a) = 0 :=
      derivation_algebraMap_eq_zero δ a
    rw [hcoe, hdZ, hzero, map_zero]
  exact ⟨derivationOfKills dZ hkill, fun z => hdZ z⟩

end DerivationExtension

end FormalDerivativeSchanuel
