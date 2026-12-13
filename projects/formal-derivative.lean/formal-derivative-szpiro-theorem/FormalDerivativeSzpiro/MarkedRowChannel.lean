import FormalDerivativeSzpiro.MarkedRowLater
import FormalDerivativeSzpiro.MarkedCenterRow

/-! Preserve all output channels at the target. The homogeneous tests
can consist only of differences at strictly later nodes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

variable {A R I J B : Type*} [CommRing A] [CommRing R] [Fintype I] [DecidableEq B]

def channelRow (f : A →+* R) (d m : ℕ) (z : J → A) (u : J → I → A)
    (t : A) (v : B → I → A) (c : B) : Prop :=
  ∃ P : I → R[X], (∀ i, (P i).natDegree ≤ d) ∧
    (∀ j, (X-C (f (z j)))^m ∣ ∑ i, f (u j i) • P i) ∧
    ∀ b, ∑ i, f (v b i) * eval (f t) (P i) = if c = b then 1 else 0

variable {d m : ℕ} {z : J → A} {u : J → I → A} {t : A} {v : B → I → A} {c : B}

theorem channel_contract {p s D : ℕ} [Fact p.Prime] {f : A →+* ZMod p}
    (hD : D < (d+1)*p^s) (h : channelRow f D (m*p^s) z u t v c) :
    channelRow f d m z u t v c := by
  obtain ⟨P,hP,hu,hv⟩ := h
  refine ⟨fun i => centerCut (f t) s (P i),fun i => center_degree ((hP i).trans_lt hD),?_,?_⟩
  · intro j
    have hj := center_contact (z := f t) (hu j)
    simp only [map_sum,map_smul] at hj
    exact hj
  · simp only [center_value]
    exact hv

private theorem channel_table (f : A →+* R) :
    channelRow f d m z u t v c ↔
      jetSolves (J := B ⊕ (J × Fin m)) f d
        (Sum.elim (fun _ => t) (fun a => z a.1))
        (Sum.elim (fun _ => 0) (fun a => a.2.val))
        (Sum.elim v (fun a => u a.1))
        (Sum.elim (fun b => if c = b then 1 else 0) (fun _ => 0)) := by
  have read (P : I → R[X]) (j : J) :
      (X-C (f (z j)))^m ∣ ∑ i, f (u j i) • P i ↔
      ∀ k < m, ∑ i, f (u j i) * eval (f (z j)) (hasseDeriv k (P i)) = 0 := by
    rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    simp only [taylor_coeff]
    simp only [map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul]
  constructor
  · rintro ⟨P,hP,hu,hv⟩
    refine ⟨P,hP,?_⟩
    rintro (b|⟨j,k⟩)
    · simpa [apply_ite f] using hv b
    · simpa using (read P j).mp (hu j) k.val k.isLt
  · rintro ⟨P,hP,he⟩
    refine ⟨P,hP,fun j => (read P j).mpr (fun k hk => ?_),?_⟩
    · simpa using he (.inr (j,⟨k,hk⟩))
    · intro b
      simpa [apply_ite f] using he (.inl b)

theorem channel_lift {K : Type*} [Field K] [NumberField K] [Fintype J] [Fintype B]
    {z : J → 𝓞 K} {u : J → I → 𝓞 K} {t : 𝓞 K} {v : B → I → 𝓞 K}
    (h : ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (f : 𝓞 K →+* ZMod p),
      N < p ∧ channelRow f d m z u t v c) :
    channelRow (algebraMap (𝓞 K) K) d m z u t v c := by
  apply (channel_table _).mpr
  apply jet_lift
  intro N
  obtain ⟨p,hp,f,hn,hs⟩ := h N
  exact ⟨p,hp,f,hn,(channel_table _).mp hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
