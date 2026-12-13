import FormalDerivativeSzpiro.MarkedRowReader

/-! If earlier target rows vanish at every later node, their local
multiples give independent vectors. No shared probe direction is needed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {K I B : Type*} [Field K] [Fintype I] [Fintype B] [DecidableEq B]
variable {n m d : ℕ}

private theorem order_key {i j : Fin n} {k l : Fin m}
    (h : j.val*m + (m-1-l.val) ≤ i.val*m + (m-1-k.val)) :
    j < i ∨ (i = j ∧ k ≤ l) := by
  rcases lt_trichotomy j i with hj|rfl|hi
  · exact Or.inl hj
  · right
    exact ⟨rfl,by omega⟩
  · have he := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from hi)
    rw [Nat.add_mul,one_mul] at he
    omega

theorem row_packing_bound (hm : 0 < m) (z : Fin n → K)
    (u : Fin n → B → I → K) (P : Fin n → B → I → K[X])
    (hd : ∀ j c i, (P j c i).natDegree ≤ d)
    (ht : ∀ j c b, ∑ i, u j b i * eval (z j) (P j c i) = if c = b then 1 else 0)
    (hv : ∀ j t, j < t → ∀ c b, (X-C (z t))^m ∣ ∑ i, u t b i • P j c i) :
    n * (m * Fintype.card B) ≤ Fintype.card I * (d+m) := by
  let U := Fin n × Fin m × B
  let D := d+m-1
  let rank (r : U) := r.1.val*m + (m-1-r.2.1.val)
  let F (r : U) (i : I) := (X-C (z r.1))^r.2.1.val * P r.1 r.2.2 i
  have hF (r : U) (i : I) : (F r i).natDegree ≤ D := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have h := hd r.1 r.2.2 i
    unfold D
    omega
  let read (r : U) := rowReader D r.2.1.val (z r.1) (u r.1 r.2.2)
  have hone (r : U) : read r (rowCoeffs D (F r)) = 1 := by
    exact (row_reader_diagonal _ _ _ (hF r)).trans ((ht _ _ _).trans (ite_eq_left rfl))
  have hzero (r s : U) (hne : r ≠ s) (hle : rank s ≤ rank r) :
      read r (rowCoeffs D (F s)) = 0 := by
    rcases r with ⟨j,k,b⟩
    rcases s with ⟨t,l,c⟩
    rcases order_key (i := j) (j := t) (k := k) (l := l) hle with h|⟨rfl,h⟩
    · apply row_reader_zero (hF _) k.isLt
      simp only [F,← mul_smul_comm,← Finset.mul_sum]
      exact dvd_mul_of_dvd_right (hv _ _ h c b) _
    · rcases h.eq_or_lt with rfl|hkl
      · have hcb : c ≠ b := fun e => hne (by rw [e])
        exact (row_reader_diagonal _ _ _ (hF _)).trans ((ht _ _ _).trans (ite_eq_right hcb))
      · apply row_reader_zero (hF _) (show k.val < l.val from hkl)
        simp only [F,← mul_smul_comm,← Finset.mul_sum]
        exact dvd_mul_right _ _
  have h := row_triangular_bound rank (fun r => rowCoeffs D (F r)) read hone hzero
  simpa only [U,Fintype.card_prod,Fintype.card_fin,show D+1=d+m by unfold D; omega] using h

end FormalDerivative.Szpiro.FieldProfile.Line
