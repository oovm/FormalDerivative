import FormalDerivativeSzpiro.MarkedPointBlock
import FormalDerivativeSzpiro.MarkedPointLater
import FormalDerivativeSzpiro.MarkedForwardRows

/-! Fix a failed target and channel before reduction, or obtain a full
family in characteristic zero. Both conclusions use strictly later tests. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField
open scoped Classical

variable {K I A B S V : Type*} [Field K] [NumberField K] [Fintype I] [Fintype A]
variable [Fintype V] [Fintype B] [DecidableEq B] {n d m H : ℕ}

def pointForward (d m : ℕ) (z : Fin n → V → K) (u : Fin n → A → B → I → K)
    (a₀ : A) (P : Fin n → B → I → MvPolynomial V K) : Prop :=
  (∀ j c i, slotCap (fun _ => 1) d (P j c i)) ∧
  (∀ j c b, ∑ i, u j a₀ b i * eval (z j) (P j c i) = if c = b then 1 else 0) ∧
  ∀ j t, j < t → ∀ c b a, (∑ i, C (u t a b i - u t a₀ b i) * P j c i) ∈
    (RingHom.ker (eval (z t))) ^ m

def pointForwardHit (ι : S → V) (d m : ℕ) (z : Fin n → V → 𝓞 K)
    (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) : Prop :=
  ∃ (j : Fin n) (c : B), pointObstruction ι d m z
    (fun r : LaterTests j B A => r.1.val)
    (fun r i => u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i) j (u j a₀) c

theorem point_forward_fork (ι : S → V) (hH : 0 < H) (hd : d+(m+1) ≤ H*(m+1))
    (hn : Fintype.card I * H ^ Fintype.card V < n * Fintype.card B)
    (z : Fin n → V → 𝓞 K) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) :
    let Z := fun j i => (z j i : K)
    let U := fun j a b i => (u j a b i : K)
    ((∃ P, pointForward d (m+1) Z U a₀ P) ∧
      ∀ P, pointForward d (m+1) Z U a₀ P →
        ∃ j t, j < t ∧ ∃ c b, ∃ r : V →₀ ℕ, r.degree < m+1 ∧ ∃ w : K, w ≠ 0 ∧
          ∀ a, (pointTranslate (Z t) (∑ i, C (U t a b i) * P j c i)).coeff r = w) ∨
    pointForwardHit ι d m z u a₀ := by
  let idx (j : Fin n) (r : LaterTests j B A) := r.1.val
  let diff (j : Fin n) (r : LaterTests j B A) (i : I) :=
    u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i
  by_cases h : ∀ j c, pointRow (algebraMap (𝓞 K) K) d (m+1)
      (fun r i => (z (idx j r) i : K)) (diff j) (fun i => (z j i : K)) (u j a₀) c
  · left
    refine ⟨?_,fun P hP => point_later_read (Nat.succ_pos m) hH hd hn _ _ a₀ P
      hP.1 hP.2.1 hP.2.2⟩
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
