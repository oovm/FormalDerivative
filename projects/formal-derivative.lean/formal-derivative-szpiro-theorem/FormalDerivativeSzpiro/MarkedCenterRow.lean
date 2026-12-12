import FormalDerivativeSzpiro.MarkedCenter

/-! A row faces arbitrary homogeneous difference tests, plus one
value at a chosen target. Only the difference tests pay for jets. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Polynomial
open scoped Classical

variable {A R I J : Type*} [CommRing A] [CommRing R] [Fintype I]

def centerRow (f : A →+* R) (d m : ℕ) (z : J → A) (u : J → I → A) (t : A) (v : I → A) :=
  ∃ P : I → R[X], (∀ i, (P i).natDegree ≤ d) ∧
    (∀ j, (X-C (f (z j)))^m ∣ ∑ i, f (u j i) • P i) ∧
    ∑ i, f (v i) * eval (f t) (P i) = 1

variable {d m : ℕ} {z : J → A} {u : J → I → A} {t : A} {v : I → A}

theorem center_row_contract {p s D : ℕ} [Fact p.Prime] {f : A →+* ZMod p}
    (hD : D < (d+1)*p^s) (h : centerRow f D (m*p^s) z u t v) :
    centerRow f d m z u t v := by
  obtain ⟨P,hP,hu,hv⟩ := h
  refine ⟨fun i => centerCut (f t) s (P i),fun i => center_degree ((hP i).trans_lt hD),?_,?_⟩
  · intro j
    have hj := center_contact (z := f t) (hu j)
    simp only [map_sum,map_smul] at hj
    exact hj
  · simp only [center_value]
    exact hv

private theorem center_row_table (f : A →+* R) :
    centerRow f d m z u t v ↔
    jetSolves (J := Option (J × Fin m)) f d
      (fun j => j.elim t (fun a => z a.1))
      (fun j => j.elim 0 (fun a => a.2.val))
      (fun j => j.elim v (fun a => u a.1))
      (fun j => j.elim 1 (fun _ => 0)) := by
  have read (P : I → R[X]) (j : J) :
      (X-C (f (z j)))^m ∣ ∑ i, f (u j i) • P i ↔
      ∀ k < m, ∑ i, f (u j i) * eval (f (z j)) (hasseDeriv k (P i)) = 0 := by
    rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    simp only [taylor_coeff]
    simp only [map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul]
  constructor
  · rintro ⟨P,hP,hu,hv⟩
    refine ⟨P,hP,?_⟩
    rintro (_|⟨j,k⟩)
    · simpa using hv
    · simpa using (read P j).mp (hu j) k.val k.isLt
  · rintro ⟨P,hP,he⟩
    refine ⟨P,hP,fun j => (read P j).mpr (fun k hk => ?_),?_⟩
    · simpa using he (some (j,⟨k,hk⟩))
    · simpa using he none

theorem center_row_lift {K : Type*} [Field K] [NumberField K] [Fintype J]
    {z : J → 𝓞 K} {u : J → I → 𝓞 K} {t : 𝓞 K} {v : I → 𝓞 K}
    (h : ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (f : 𝓞 K →+* ZMod p),
      N < p ∧ centerRow f d m z u t v) :
    centerRow (algebraMap (𝓞 K) K) d m z u t v := by
  apply (center_row_table _).mpr
  apply jet_lift
  intro N
  obtain ⟨p,hp,f,hn,hs⟩ := h N
  exact ⟨p,hp,f,hn,(center_row_table _).mp hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
