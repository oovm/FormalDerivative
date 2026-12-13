import FormalDerivativeSzpiro.MarkedChannelBlock

/-! Choose the characteristic-zero rows simultaneously, or fix a single
inconsistent target and channel before choosing the reduction prime. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

variable {K I B A : Type*} [Field K] [NumberField K] [Fintype I] [Fintype B] [DecidableEq B]
variable {n : ℕ}

abbrev LaterTests (j : Fin n) (B A : Type*) := {t : Fin n // j < t} × B × A

def forwardHit (S : Type*) (d m : ℕ) (z : Fin n → 𝓞 K)
    (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) : Prop :=
  ∃ (j : Fin n) (c : B), channelObstruction S d m z
    (fun r : LaterTests j B A => r.1.val)
    (fun r i => u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i) j (u j a₀) c

def forwardRows (d m : ℕ) (z : Fin n → K)
    (u : Fin n → A → B → I → K) (a₀ : A) (P : Fin n → B → I → K[X]) : Prop :=
  (∀ j c i, (P j c i).natDegree ≤ d) ∧
  (∀ j c b, ∑ i, u j a₀ b i * eval (z j) (P j c i) = if c = b then 1 else 0) ∧
  ∀ j t, j < t → ∀ c b a, (X-C (z t))^m ∣
    ∑ i, (u t a b i - u t a₀ b i) • P j c i

theorem forward_rows_or_hit [Fintype A] (S : Type*) (d m : ℕ) {z : Fin n → 𝓞 K}
    (hz : Function.Injective z) (u : Fin n → A → B → I → 𝓞 K) (a₀ : A) :
    (∃ P, forwardRows d m (fun j => (z j : K)) (fun j a b i => (u j a b i : K)) a₀ P) ∨
    forwardHit S d m z u a₀ := by
  let f := algebraMap (𝓞 K) K
  let idx (j : Fin n) (r : LaterTests j B A) := r.1.val
  let diff (j : Fin n) (r : LaterTests j B A) (i : I) :=
    u r.1.val r.2.2 r.2.1 i - u r.1.val a₀ r.2.1 i
  by_cases h : ∀ j c, channelRow f d m (z ∘ idx j) (diff j) (z j) (u j a₀) c
  · left
    unfold channelRow at h
    choose P hP using h
    refine ⟨P,fun j c => (hP j c).1,fun j c => (hP j c).2.2,?_⟩
    intro j t hj c b a
    have hv := (hP j c).2.1 (⟨t,hj⟩,b,a)
    simp only [diff,map_sub] at hv
    exact hv
  · push Not at h
    obtain ⟨j,c,hno⟩ := h
    exact Or.inr ⟨j,c,channel_block S (idx j) j hz hno⟩

end FormalDerivative.Szpiro.FieldProfile.Line
