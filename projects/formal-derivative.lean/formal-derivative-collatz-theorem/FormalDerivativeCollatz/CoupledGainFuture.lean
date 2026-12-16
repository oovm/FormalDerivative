import FormalDerivativeCollatz.CoupledGainEarly

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Every positive continuation after a realized prefix occupies a
    full class inside the original class. The parameter shift need
    not be a multiple of the finer modulus. -/
theorem gain_extend_word {u w : List ℕ} {v : ℕ} (hu : u ≠ [])
    (hp : ∀ i ∈ u, 0 < i) (hw : ∀ i ∈ w, 0 < i) (hr : Realizes u v)
    (B : ℕ) : ∃ t ≥ B, t < B+2^w.sum ∧
      Realizes (u++w) (v+2^(u.sum+1)*t) := by
  have hn : u++w ≠ [] := by simp [hu]
  have hpos : ∀ i ∈ u++w, 0 < i := by
    intro i hi
    exact (List.mem_append.mp hi).elim (hp i) (hw i)
  obtain ⟨c,_,_,hc⟩ := realizes_class hn hpos
  obtain ⟨r,_,_,he⟩ := realizes_class hu hp
  have hpre : ∀ (p : List ℕ) (y : ℕ), Realizes (p++w) y → Realizes p y := by
    intro p
    induction p with
    | nil => exact fun y _ => realizes_nil y
    | cons a p ih =>
      intro y hy
      rw [List.cons_append,realizes_cons] at hy
      exact (realizes_cons _ _ _).mpr ⟨hy.1,hy.2.1,ih _ hy.2.2⟩
  have hm := ((he c).mp (hpre u c ((hc c).mpr (Nat.ModEq.refl _)))).trans
    ((he v).mp hr).symm
  have hm' : c ≡ v+2^(u.sum+1)*B [MOD 2^(u.sum+1)] := by
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact hm
  let M := 2^(u.sum+1)
  let N := 2^w.sum
  let z := v+M*B
  have hN : 0 < N := by unfold N; positivity
  let k := (c/M + N - (z/M)%N)%N
  have hk : k < N := Nat.mod_lt _ hN
  have hk' : z/M + k ≡ c/M [MOD N] := by
    have hp' := Nat.mod_lt (z/M) hN
    have hb : z/M ≡ (z/M)%N [MOD N] := Nat.mod_mod .. |>.symm
    have hd : k ≡ c/M+N-(z/M)%N [MOD N] := Nat.mod_mod _ _
    refine (hb.add hd).trans ?_
    rw [Nat.add_sub_of_le (hp'.le.trans (Nat.le_add_left N (c/M)))]
    exact Nat.add_mod_right _ _
  refine ⟨B+k,by omega,by omega,(hc _).mpr ?_⟩
  rw [List.sum_append,show u.sum+w.sum+1 = u.sum+1+w.sum by omega,pow_add]
  have hh := (hk'.mul_left' M).add_left (z%M)
  have hmod : z%M = c%M := hm'.symm
  rw [mul_add,← add_assoc,Nat.mod_add_div] at hh
  rw [hmod,Nat.mod_add_div] at hh
  simpa only [mul_add,← add_assoc,M,z] using hh

/-- Prescribing the exact witness leaves the entire finite future free.
    Each parameter interval of the stated length contains such a start. -/
theorem exact_gain_free_future {w : List ℕ} (hw : ∀ i ∈ w, 0 < i) (B : ℕ) :
    ∃ t ≥ B, t < B+2^w.sum ∧ ∃ x a : ℕ → ℕ, x 0 = 63+262144*t ∧
      (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
      (∀ k : ℕ, 0 < k → k ≤ 12 → x 0 < x k) ∧
      lagLevel x 0 6 < lagLevel x 6 6 ∧
      gainDigit x 0 6 = 9 ∧ gainDigit x 6 6 = 9 ∧ branchBlock a 12 w.length = w := by
  let p : List ℕ := [1,1,1,1,1,4,1,2,1,1,2,1]
  have hp : ∀ i ∈ p, 0 < i := by simp [p]
  have hr : Realizes p 63 := by norm_num [p,Realizes,Nat.odd_iff]
  obtain ⟨t,hb,ht,hv⟩ := gain_extend_word (by decide : p ≠ []) hp hw hr B
  change Realizes (p++w) (63+262144*t) at hv
  obtain ⟨x,a,hx,h,ho⟩ := odd_orbit_exists
    (show Odd (63+262144*t) by rw [Nat.odd_iff]; omega)
  obtain ⟨hl,hg,hf,hf'⟩ := exact_gain_before_descent h ho t hx
  refine ⟨t,hb,ht,x,a,hx,h,ho,hl,hg,hf,hf',?_⟩
  rw [← hx] at hv
  have ht' := realizes_word_unique_of_odd _ (p++w) _ (ho 0)
    (realizes_branchBlock x a h ho 0 (p++w).length) hv (branchBlock_length _ _ _)
  rw [List.length_append, Nat.add_comm, show p.length = 12 by rfl] at ht'
  simp only [p,List.cons_append,List.nil_append,branchBlock,List.cons.injEq] at ht'
  exact ht'.2.2.2.2.2.2.2.2.2.2.2.2

end FormalDerivativeCollatz.Coupling
