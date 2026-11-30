import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Basic

import FormalDerivative.Foundation.LogMap
import FormalDerivative.Foundation.PrimeMonoid
import FormalDerivative.Foundation.UniversalLog

/-!
# 一元域核心

一元域（F₁）以交换乘法幺半群为已确定的乘法底座；加法尚未选定，但域公理
保留为对候选加法及其与乘法相容性的约束。本文件区分四层：

* `F1Object`：只有乘法确定的对象；
* `F1Hom`：保持乘法与单位的态射；
* `FieldAxioms`：同一载体上候选加法、零、负元与逆元应满足的域公理；
* `FieldCompletion`：选定一个域载体，并用保乘法连接映射把原对象送入该域。

只有 `FieldCompletion` 才携带 Lean `Field` 实例。`FieldAxioms` 是规格，
不表示存在满足它的运算，也不能从规格推出某个对象已经是域。

最小乘法基对象与带零基对象分开：非零部分只有单位元，带零版本必须区分
`0` 与 `1`。正整数是素数自由生成的乘法对象，经 `NatPosLog` 接入
`UniversalLog` 的万有值域。
-/

namespace FormalDerivative
namespace F1

universe u

/-- 一元域乘法对象：交换乘法幺半群。乘法已确定，加法不属于这一层。 -/
structure F1Object where
  Carrier : Type u
  commMonoid : CommMonoid Carrier

attribute [instance] F1Object.commMonoid

namespace F1Object

instance : CoeSort F1Object (Type u) := ⟨Carrier⟩

/-- 由交换乘法幺半群构造一元域乘法对象。 -/
def of (M : Type u) [CommMonoid M] : F1Object :=
  ⟨M, inferInstance⟩

/-- 最小乘法基对象：非零部分只有单位元。 -/
def base : F1Object :=
  of Unit

/-- 带零的最小基对象：在非零部分上添吸收零元，`0` 与 `1` 必须区分。 -/
def baseWithZero : F1Object :=
  of (WithZero Unit)

/-- 正整数乘法对象：素数自由生成的交换乘法幺半群。 -/
def natPos : F1Object :=
  of NatPos

end F1Object

/-- 带零一元域乘法对象：乘法、单位与吸收零元已确定，加法仍不在这一层。 -/
structure F1ObjectWithZero where
  Carrier : Type u
  commMonoidWithZero : CommMonoidWithZero Carrier

attribute [instance] F1ObjectWithZero.commMonoidWithZero

namespace F1ObjectWithZero

instance : CoeSort F1ObjectWithZero (Type u) := ⟨Carrier⟩

/-- 由交换乘法幺半群带零结构构造对象。 -/
def of (M : Type u) [CommMonoidWithZero M] : F1ObjectWithZero :=
  ⟨M, inferInstance⟩

/-- 忘却吸收零元，只保留乘法对象。 -/
def toF1Object (X : F1ObjectWithZero) : F1Object :=
  letI := X.commMonoidWithZero
  F1Object.of X.Carrier

/-- 最小带零基对象：在单元素非零部分上添吸收零元。 -/
def base : F1ObjectWithZero :=
  of (WithZero Unit)

end F1ObjectWithZero

/-- 带零基对象忘却零元后与 `F1Object.baseWithZero` 一致。 -/
@[simp]
theorem F1ObjectWithZero.base_toF1Object :
    F1ObjectWithZero.base.toF1Object = F1Object.baseWithZero := rfl

/-- 带零一元域乘法对象的态射：保持乘法、单位与零。 -/
structure F1ZeroHom (X Y : F1ObjectWithZero) where
  toMonoidWithZeroHom : X.Carrier →*₀ Y.Carrier

namespace F1ZeroHom

@[ext]
theorem ext {X Y : F1ObjectWithZero} {f g : F1ZeroHom X Y}
    (h : f.toMonoidWithZeroHom = g.toMonoidWithZeroHom) : f = g := by
  cases f
  cases g
  congr

/-- 恒等态射。 -/
def id (X : F1ObjectWithZero) : F1ZeroHom X X where
  toMonoidWithZeroHom := MonoidWithZeroHom.id X.Carrier

/-- 态射复合。 -/
def comp {X Y Z : F1ObjectWithZero} (g : F1ZeroHom Y Z) (f : F1ZeroHom X Y) :
    F1ZeroHom X Z where
  toMonoidWithZeroHom := g.toMonoidWithZeroHom.comp f.toMonoidWithZeroHom

@[simp]
theorem id_comp {X Y : F1ObjectWithZero} (f : F1ZeroHom X Y) : comp (id Y) f = f := by
  ext
  simp [comp, id]

@[simp]
theorem comp_id {X Y : F1ObjectWithZero} (f : F1ZeroHom X Y) : comp f (id X) = f := by
  ext
  simp [comp, id]

theorem assoc {W X Y Z : F1ObjectWithZero} (h : F1ZeroHom Y Z) (g : F1ZeroHom X Y)
    (f : F1ZeroHom W X) : comp h (comp g f) = comp (comp h g) f := by
  ext
  simp [comp, MonoidWithZeroHom.comp_assoc]

/-- 非零部分只有单位元的对象到任意带零对象的乘法映射。 -/
private def baseUnitHom (X : F1ObjectWithZero) : Unit →* X.Carrier where
  toFun _ := 1
  map_one' := rfl
  map_mul' := by
    intro a b
    exact (one_mul 1).symm

/-- 最小带零基对象到任意带零对象的唯一结构态射。 -/
def base (X : F1ObjectWithZero) : F1ZeroHom F1ObjectWithZero.base X where
  toMonoidWithZeroHom :=
    WithZero.lift' (baseUnitHom X)

theorem base_unique (X : F1ObjectWithZero) (f : F1ZeroHom F1ObjectWithZero.base X) :
    f = base X := by
  apply F1ZeroHom.ext
  rw [WithZero.lift'_unique f.toMonoidWithZeroHom]
  congr 1
  ext u
  have hu : u = () := Subsingleton.elim u ()
  subst hu
  change f.toMonoidWithZeroHom (1 : WithZero Unit) = 1
  exact map_one f.toMonoidWithZeroHom

end F1ZeroHom

/-- 一元域乘法对象的态射：保持乘法与单位。 -/
structure F1Hom (X Y : F1Object) where
  toMonoidHom : X.Carrier →* Y.Carrier

namespace F1Hom

@[ext]
theorem ext {X Y : F1Object} {f g : F1Hom X Y}
    (h : f.toMonoidHom = g.toMonoidHom) : f = g := by
  cases f
  cases g
  congr

/-- 恒等态射。 -/
def id (X : F1Object) : F1Hom X X where
  toMonoidHom := MonoidHom.id X.Carrier

/-- 态射复合。 -/
def comp {X Y Z : F1Object} (g : F1Hom Y Z) (f : F1Hom X Y) : F1Hom X Z where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom

@[simp]
theorem id_comp {X Y : F1Object} (f : F1Hom X Y) : comp (id Y) f = f := by
  ext
  simp [comp, id]

@[simp]
theorem comp_id {X Y : F1Object} (f : F1Hom X Y) : comp f (id X) = f := by
  ext
  simp [comp, id]

theorem assoc {W X Y Z : F1Object} (h : F1Hom Y Z) (g : F1Hom X Y) (f : F1Hom W X) :
    comp h (comp g f) = comp (comp h g) f := by
  ext
  simp [comp, MonoidHom.comp_assoc]

end F1Hom

namespace F1Hom

/-- 最小乘法基对象到任意乘法对象的唯一结构态射。 -/
def base (X : F1Object) : F1Hom F1Object.base X where
  toMonoidHom :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by
        intro a b
        simp }

theorem base_unique (X : F1Object) (f : F1Hom F1Object.base X) : f = base X := by
  apply F1Hom.ext
  ext x
  have : Subsingleton F1Object.base.Carrier := inferInstanceAs (Subsingleton Unit)
  have hx : x = () := Subsingleton.elim x ()
  subst hx
  change f.toMonoidHom (1 : Unit) = 1
  exact map_one f.toMonoidHom

end F1Hom

/-- 待定加法的域公理规格：乘法由一元域对象固定，加法、零、负元与逆元是候选参数。

这是约束，不表示这样的参数存在。只有具体给出候选运算并证明全部字段后，
才能讨论相应的域实例或域完成。 -/
structure FieldAxioms (X : F1Object) where
  add : X.Carrier → X.Carrier → X.Carrier
  zero : X.Carrier
  neg : X.Carrier → X.Carrier
  inv : X.Carrier → X.Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  left_distrib : ∀ a b c, a * add b c = add (a * b) (a * c)
  right_distrib : ∀ a b c, add a b * c = add (a * c) (b * c)
  zero_mul : ∀ a, zero * a = zero
  mul_zero : ∀ a, a * zero = zero
  one_ne_zero : (1 : X.Carrier) ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → a * inv a = 1
  inv_mul_cancel : ∀ a, a ≠ zero → inv a * a = 1
  inv_zero : inv zero = zero

/-- 同一载体上存在满足域公理的候选加法。`Nonempty` 只表示规格可满足，
不在对象上放置任何运算数据。 -/
def AdmitsSameCarrierCompletion (X : F1Object) : Prop :=
  Nonempty (FieldAxioms X)

/-- 由域实例得到同一载体上的待定加法规格。 -/
def FieldAxioms.ofField (K : Type u) [Field K] : FieldAxioms (F1Object.of K) := by
  letI : Field (F1Object.of K).Carrier := ‹Field K›
  exact
    { add := fun a b => a + b
      zero := 0
      neg := fun a => -a
      inv := fun a => a⁻¹
      add_assoc := AddSemigroup.add_assoc
      add_comm := AddCommMagma.add_comm
      zero_add := AddZeroClass.zero_add
      add_zero := AddZeroClass.add_zero
      neg_add_cancel := AddGroup.neg_add_cancel
      left_distrib := Distrib.left_distrib
      right_distrib := Distrib.right_distrib
      zero_mul := MulZeroClass.zero_mul
      mul_zero := MulZeroClass.mul_zero
      one_ne_zero := by
        intro h
        have hsub : Subsingleton K := subsingleton_of_zero_eq_one h.symm
        obtain ⟨x, y, hxy⟩ := Nontrivial.exists_pair_ne (α := K)
        exact hxy (hsub.elim x y)
      mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
      inv_mul_cancel := fun a ha => inv_mul_cancel₀ ha
      inv_zero := _root_.inv_zero }

/-- 由候选运算与域公理构造 Lean `Field` 实例；乘法沿用一元域对象的乘法。

这条构造与 `FieldAxioms.ofField` 一起，把“待定加法的规格”与“已选定的域实例”
接成可检查的双向通道。 -/
noncomputable def FieldAxioms.toField {X : F1Object} (h : FieldAxioms X) : Field X.Carrier := by
  letI : Zero X.Carrier := ⟨h.zero⟩
  letI : Add X.Carrier := ⟨h.add⟩
  letI : Neg X.Carrier := ⟨h.neg⟩
  letI : Sub X.Carrier := ⟨fun a b => h.add a (h.neg b)⟩
  letI : Inv X.Carrier := ⟨h.inv⟩
  letI : Div X.Carrier := ⟨fun a b => a * h.inv b⟩
  letI : Nontrivial X.Carrier := ⟨1, h.zero, h.one_ne_zero⟩
  letI : Semiring X.Carrier :=
    { add := h.add
      add_assoc := h.add_assoc
      zero := h.zero
      zero_add := h.zero_add
      add_zero := h.add_zero
      nsmul := nsmulRec
      add_comm := h.add_comm
      mul := (· * ·)
      mul_assoc := mul_assoc
      one := 1
      one_mul := one_mul
      mul_one := mul_one
      npow := npowRec
      zero_mul := h.zero_mul
      mul_zero := h.mul_zero
      left_distrib := h.left_distrib
      right_distrib := h.right_distrib }
  letI : Ring X.Carrier :=
    { (inferInstance : Semiring X.Carrier) with
      neg := h.neg
      sub := fun a b => h.add a (h.neg b)
      zsmul := zsmulRec
      neg_add_cancel := h.neg_add_cancel }
  letI : CommRing X.Carrier := CommRing.mk fun a b => mul_comm a b
  letI : NNRatCast X.Carrier := ⟨NNRat.castRec⟩
  letI : RatCast X.Carrier := ⟨Rat.castRec⟩
  exact Field.mk
    (toCommRing := inferInstance)
    (toInv := ⟨h.inv⟩)
    (toDiv := ⟨fun a b => a * h.inv b⟩)
    (toZPow := ⟨zpowRec⟩)
    (mul_inv_cancel := h.mul_inv_cancel)
    (inv_zero := h.inv_zero)
    (nnqsmul := fun q a => (q : X.Carrier) * a)
    (qsmul := fun q a => (q : X.Carrier) * a)

/-- 具体化后的域乘法与原一元域对象的乘法一致。 -/
theorem FieldAxioms.toField_mul {X : F1Object} (h : FieldAxioms X) (a b : X.Carrier) :
    h.toField.mul a b = a * b := rfl

/-- 由域实例取出的规格再具体化，其乘法仍是原域乘法。 -/
theorem FieldAxioms.ofField_toField_mul (K : Type u) [Field K] (a b : K) :
    (FieldAxioms.ofField K).toField.mul a b = a * b := rfl

/-- 单元素载体不能补成非平凡域：`0 = 1` 与 `one_ne_zero` 矛盾。 -/
theorem base_not_admits_same_carrier_completion :
    ¬ AdmitsSameCarrierCompletion F1Object.base := by
  rintro ⟨h⟩
  exact h.one_ne_zero (Subsingleton.elim (1 : Unit) h.zero)

/-- 加法完成：在（可能扩张的）域载体上选定域结构，并用保乘法映射连接原对象。

只有这里携带 Lean `Field` 实例；`connect` 是原乘法对象进入完成域的保乘法
映射，方向是 `X.Carrier → Carrier`，不是从域回到原对象。完成可以改变承载集，
例如正整数对象完成到 `ℚ`。这个结构不要求 `connect` 单射：通用域值实现允许
识别原对象中的不同元素。需要保真嵌入时使用 `FaithfulFieldCompletion`。 -/
structure FieldCompletion (X : F1Object) where
  Carrier : Type u
  [field : Field Carrier]
  connect : X.Carrier →* Carrier

attribute [instance] FieldCompletion.field

namespace FieldCompletion

/-- 完成后的乘法对象：忘却加法，只保留域载体的乘法。 -/
def toF1Object {X : F1Object} (c : FieldCompletion X) : F1Object :=
  letI := c.field
  F1Object.of c.Carrier

/-- 完成到乘法对象的比较映射。 -/
def forget {X : F1Object} (c : FieldCompletion X) : F1Hom X c.toF1Object where
  toMonoidHom := c.connect

end FieldCompletion

/-- 一元域对象可完成到一个域。该性质只记录存在性，不构造运算。 -/
def AdmitsCompletion (X : F1Object.{u}) : Prop :=
  Nonempty (FieldCompletion.{u} X)

/-- 保真加法完成：连接映射是单射，原乘法对象被嵌入完成域。

`FieldCompletion` 允许一般保乘法映射，甚至把多个元素送到同一个域元素；
研究真正要求的“原乘法信息被保留”时，必须使用这里的单射条件。 -/
structure FaithfulFieldCompletion (X : F1Object) where
  Carrier : Type u
  [field : Field Carrier]
  connect : X.Carrier →* Carrier
  injective : Function.Injective connect

attribute [instance] FaithfulFieldCompletion.field

namespace FaithfulFieldCompletion

/-- 忘记保真条件，得到普通加法完成。 -/
def toCompletion {X : F1Object} (c : FaithfulFieldCompletion X) : FieldCompletion X :=
  { Carrier := c.Carrier
    field := c.field
    connect := c.connect }

end FaithfulFieldCompletion

/-- 一元域对象可保真嵌入一个域。 -/
def AdmitsFaithfulCompletion (X : F1Object.{u}) : Prop :=
  Nonempty (FaithfulFieldCompletion.{u} X)

namespace BaseWithZeroCompletion

private def unitsToZMod2 : Unit →* ZMod 2 where
  toFun _ := 1
  map_one' := rfl
  map_mul' := by
    intro a b
    simp

/-- 带零最小基对象可完成到二元域 `ZMod 2`。 -/
def completion : FieldCompletion F1Object.baseWithZero :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI field : Field (ZMod 2) := inferInstance
  { Carrier := ZMod 2
    field := field
    connect := (WithZero.lift' unitsToZMod2).toMonoidHom }

end BaseWithZeroCompletion

namespace NatPosCompletion

/-- 正整数乘法对象进入 `ℚ` 的典范乘法映射。 -/
def toRat : NatPos →* ℚ where
  toFun n := (n.1 : ℚ)
  map_one' := by
    push_cast
    rfl
  map_mul' := by
    intro a b
    change ((a.1 * b.1 : ℕ) : ℚ) = (a.1 : ℚ) * (b.1 : ℚ)
    push_cast
    rfl

/-- 正整数乘法对象可完成到 `ℚ`；承载集发生扩张，连接映射只保乘法与单位。 -/
def completion : FieldCompletion F1Object.natPos :=
  { Carrier := ℚ
    field := inferInstance
    connect := toRat }

end NatPosCompletion

theorem baseWithZero_admits_completion :
    AdmitsCompletion F1Object.baseWithZero :=
  ⟨BaseWithZeroCompletion.completion⟩

theorem natPos_admits_completion :
    AdmitsCompletion F1Object.natPos :=
  ⟨NatPosCompletion.completion⟩

namespace NatPosFaithfulCompletion

/-- 正整数乘法对象保真嵌入 `ℚ`：自然数到有理数的典范映射是单射。 -/
def completion : FaithfulFieldCompletion F1Object.natPos where
  Carrier := ℚ
  field := inferInstance
  connect := NatPosCompletion.toRat
  injective := by
    intro a b h
    apply Subtype.ext
    exact Nat.cast_injective h

end NatPosFaithfulCompletion

theorem natPos_admits_faithful_completion :
    AdmitsFaithfulCompletion F1Object.natPos :=
  ⟨NatPosFaithfulCompletion.completion⟩

namespace NatPosLog

/-- 非负整数嵌入整数加法幺半群。 -/
def natToIntAddHom : ℕ →+ ℤ where
  toFun := fun n => (n : ℤ)
  map_zero' := rfl
  map_add' := by
    intro a b
    exact Int.natCast_add a b

/-- 素因子指数向量，系数提升到整数。 -/
noncomputable def factorizationIntHom : (ℕ →₀ ℕ) →+ (ℕ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom natToIntAddHom

/-- 正整数的素因子指数向量，系数取值于整数。 -/
noncomputable def factorizationInt (n : ℕ) : ℕ →₀ ℤ :=
  factorizationIntHom n.factorization

/-- 把全部自然数下标限制到素数下标。 -/
noncomputable def primeIndexIntHom : (ℕ →₀ ℤ) →+ (PrimeIndex →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (f := fun p : PrimeIndex => p.1) Subtype.val_injective

/-- 正整数的素数索引赋值向量。 -/
noncomputable def primeIndexInt (n : NatPos) : PrimeIndex →₀ ℤ :=
  primeIndexIntHom (factorizationInt n.1)

theorem factorizationInt_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    factorizationInt (a * b) = factorizationInt a + factorizationInt b := by
  simp [factorizationInt, Nat.factorization_mul ha hb, map_add]

theorem primeIndexInt_mul (a b : NatPos) :
    primeIndexInt (a * b) = primeIndexInt a + primeIndexInt b := by
  change primeIndexIntHom (factorizationInt (a.1 * b.1)) =
    primeIndexIntHom (factorizationInt a.1) + primeIndexIntHom (factorizationInt b.1)
  rw [factorizationInt_mul a.2 b.2, map_add]

/-- 正整数乘法对象到万有值域的对数形式映射：取全部素数指数。 -/
noncomputable def natPosLog : LogMap NatPos (UniversalValue PrimeIndex) where
  toFun n := Multiplicative.ofAdd (primeIndexInt n)
  map_one' := by
    change primeIndexIntHom (factorizationInt (1 : ℕ)) = 0
    simp [primeIndexInt, factorizationInt, Nat.factorization_one]
  map_mul' := by
    intro a b
    simp [primeIndexInt_mul a b]

/-- 对数形式映射在素数 `p` 上的取值就是 `p` 在 `n` 中的指数。 -/
@[simp]
theorem natPosLog_apply (n : NatPos) (p : PrimeIndex) :
    Multiplicative.toAdd (natPosLog n) p = (n.1.factorization p.1 : ℤ) := by
  rfl

/-- 万有值域的展开：`ℓ n = Σ_p v_p(n) • [p]`。 -/
theorem natPosLog_eq_sum (n : NatPos) :
    Multiplicative.toAdd (natPosLog n) =
      (primeIndexInt n).sum fun p e => e • Finsupp.single p (1 : ℤ) := by
  simp only [Finsupp.smul_single_one, Finsupp.sum_single]
  rfl

/-- 素数自身的素数索引赋值向量就是对应的单点向量。 -/
theorem primeIndexInt_prime (p : PrimeIndex) :
    primeIndexInt ⟨p.1, p.2.ne_zero⟩ = Finsupp.single p (1 : ℤ) := by
  ext q
  simp [primeIndexInt, factorizationInt, primeIndexIntHom, factorizationIntHom,
    Nat.Prime.factorization p.2, Finsupp.single_apply, natToIntAddHom]

/-- 正整数的万有对数映射就是单点素数权重的唯一延拓。 -/
theorem natPosLog_eq_primeExtension :
    natPosLog = primeExtension (fun p : PrimeIndex => Finsupp.single p (1 : ℤ)) := by
  apply primeExtension_unique (fun p : PrimeIndex => Finsupp.single p (1 : ℤ)) natPosLog
  intro p
  change primeIndexInt ⟨p.1, p.2.ne_zero⟩ = Finsupp.single p (1 : ℤ)
  exact primeIndexInt_prime p

end NatPosLog

/-- 一元域乘法对象的自由线性化：幺半群代数。 -/
abbrev linearize (X : F1Object) (R : Type u) [CommSemiring R] : Type u :=
  MonoidAlgebra R X.Carrier

/-- 原乘法对象进入自由线性化的典范乘法映射。 -/
noncomputable def linearizeOf (X : F1Object) (R : Type u) [CommSemiring R] :
    X.Carrier →* linearize X R :=
  MonoidAlgebra.of R X.Carrier

/-- 自由线性化的泛性质：任意乘法映射唯一延拓为 `R`-代数同态。 -/
theorem linearize_lift {X : F1Object} {R A : Type u} [CommSemiring R] [Semiring A]
    [Algebra R A] (f : X.Carrier →* A) :
    ∃! F : linearize X R →ₐ[R] A, F.toMonoidHom.comp (linearizeOf X R) = f := by
  refine ⟨MonoidAlgebra.lift R A X.Carrier f, ?_, ?_⟩
  · ext x
    simp [linearizeOf]
  · intro F hF
    rw [MonoidAlgebra.lift_unique' F]
    have h : (F : linearize X R →* A).comp (MonoidAlgebra.of R X.Carrier) = f := by
      simpa [linearizeOf] using hF
    rw [h]

/- 带零对象的默认自由线性化把源吸收零元送到基向量 `[0]`，不是代数零元；
需要把两者识别时，必须另行构造商代数，不能直接沿用普通幺半群代数。 -/

end F1
end FormalDerivative
