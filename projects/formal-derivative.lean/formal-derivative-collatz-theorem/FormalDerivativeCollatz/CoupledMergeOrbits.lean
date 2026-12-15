import FormalDerivativeCollatz.CoupledMergePacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

theorem shortcut_read_count (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑S)
    (l k y D : ℕ) (hl : l ≤ k) (hd : 2^k*1000^2 ≤ D^2) :
    (S.filter (fun x => shortcut^[l] (f x) = y)).card ≤ D := by
  have ht := mergeFiber_square l y
  have hb : (mergeFiber l y).card^2 ≤ D^2 :=
    ht.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl)).trans hd)
  refine le_trans ?_ ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le D)
    (by decide : (2:ℕ) ≠ 0)).mp hb)
  apply card_le_card_of_injOn f
  · exact fun x hx => (mem_mergeFiber ..).mpr (mem_filter.mp hx).2
  · exact hf.mono (fun x hx => (mem_filter.mp hx).1)

theorem remainder_read_count (S : Finset ℕ) (Q H r : ℕ) (hQ : 0 < Q)
    (hS : ∀ x ∈ S, x < Q*H) : (S.filter (fun x => x%Q = r)).card ≤ H := by
  suffices (S.filter (fun x => x%Q = r)).card ≤ (range H).card by simpa using this
  apply card_le_card_of_injOn (fun x => x/Q)
  · intro x hx
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hQ,mul_comm]
    exact hS x (mem_filter.mp hx).1
  · intro x hx y hy he
    change x/Q = y/Q at he
    have hx' := Nat.div_add_mod x Q
    rw [he,(mem_filter.mp hx).2,← (mem_filter.mp hy).2,Nat.div_add_mod] at hx'
    exact hx'.symm

/-- Every pair of retained parameters separates all readings up to time k,
    including comparisons between different times and between different inputs. -/
theorem pack_orbits (S : Finset ℕ) (F : Finset (ℕ → ℕ)) (k H D : ℕ)
    (hS : ∀ x ∈ S, x < 2^k*H) (hd : 2^k*1000^2 ≤ D^2) (hh : H ≤ D)
    (hf : ∀ f ∈ F, Set.InjOn f ↑S) :
    ∃ A ⊆ S, S.card ≤ A.card * ((F.card*(k+1)+1)^2 * D) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x%2^k ≠ y%2^k ∧
      ∀ f ∈ F, ∀ g ∈ F, ∀ l ≤ k, ∀ m ≤ k, shortcut^[l] (f x) ≠ shortcut^[m] (g y) := by
  let I := (F ×ˢ range (k+1)).insertNone
  let read : Option ((ℕ → ℕ) × ℕ) → ℕ → ℕ
    | none => fun x => x%2^k
    | some (f,l) => fun x => shortcut^[l] (f x)
  have hI : none ∈ I := by simp [I]
  have hb : ∀ i ∈ I, ∀ y, (S.filter fun x => read i x = y).card ≤ D := by
    rintro (_|⟨f,l⟩) hi y
    · exact (remainder_read_count S _ H y (by positivity) hS).trans hh
    · simp [I] at hi
      exact shortcut_read_count S f (hf f hi.1) l k y D hi.2 hd
  obtain ⟨A,ha,hc,hsep⟩ := pack_reads S I read ⟨none,hI⟩ D hb
  refine ⟨A,ha,?_,?_⟩
  · simpa [I,pow_two,mul_assoc] using hc
  intro x hx y hy hne
  specialize hsep x hx y hy hne
  refine ⟨hsep none hI none hI,?_⟩
  intro f hf g hg l hl m hm
  exact hsep (some (f,l)) (by simp [I,hf,hl]) (some (g,m)) (by simp [I,hg,hm])

end FormalDerivativeCollatz.Coupling
