import FormalDerivativeSzpiro.MarkedPointBlock

/-! A target tests all differences through its own node. In particular
the normalization and the current-node differences share one row. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField
open scoped Classical

variable {K I A B S V : Type*} [Field K] [NumberField K] [Fintype I] [Fintype A]
variable [Fintype V] [Fintype B] [DecidableEq B] {n d m : ℕ}

abbrev PrefixTests (j : Fin n) (B A : Type*) := {t : Fin n // t ≤ j} × B × A

def pointPrefix (d m : ℕ) (z : Fin n → V → K) (u : Fin n → A → B → I → K)
    (a₀ : A) (P : Fin n → B → I → MvPolynomial V K) : Prop :=
  (∀ j c i, slotCap (fun _ => 1) d (P j c i)) ∧
  (∀ j c b, ∑ i, u j a₀ b i * eval (z j) (P j c i) = if c = b then 1 else 0) ∧
  ∀ j t, t ≤ j → ∀ c b a, (∑ i, C (u t a b i - u t a₀ b i) * P j c i) ∈
    (RingHom.ker (eval (z t))) ^ m

def pointPrefixHit (ι : S → V) (d m : ℕ) (z : Fin n → V → 𝓞 K)
    (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) : Prop :=
  ∃ (j : Fin n) (c : B), pointObstruction ι d m z
    (fun r : PrefixTests j B A => r.1.val)
    (fun r i => u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i) j (u j a₀) c

theorem point_prefix_fork (ι : S → V)
    (z : Fin n → V → 𝓞 K) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) :
    let Z := fun j i => (z j i : K)
    let U := fun j a b i => (u j a b i : K)
    (∃ P, pointPrefix d (m+1) Z U a₀ P) ∨
    pointPrefixHit ι d m z u a₀ := by
  let idx (j : Fin n) (r : PrefixTests j B A) := r.1.val
  let diff (j : Fin n) (r : PrefixTests j B A) (i : I) :=
    u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i
  by_cases h : ∀ j c, pointRow (algebraMap (𝓞 K) K) d (m+1)
      (fun r i => (z (idx j r) i : K)) (diff j) (fun i => (z j i : K)) (u j a₀) c
  · left
    unfold pointRow at h
    choose P hP using h
    refine ⟨P,fun j c => (hP j c).1,fun j c => (hP j c).2.2,?_⟩
    intro j t hj c b a
    have hv := (hP j c).2.1 (⟨t,hj⟩,b,a)
    simp only [diff,map_sub] at hv
    simpa only [map_sub] using hv
  · push Not at h
    obtain ⟨j,c,hno⟩ := h
    exact Or.inr ⟨j,c,point_block ι (idx j) j hno⟩

end FormalDerivative.Szpiro.FieldProfile.Line
