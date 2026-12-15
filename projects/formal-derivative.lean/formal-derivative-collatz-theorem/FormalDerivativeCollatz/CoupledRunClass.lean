import FormalDerivativeCollatz.CoupledRunGain

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem prefix_odd_divisor {m u : ℕ} (h : ∀ i < m, shortcut^[i] u % 2 = 1) :
    2^m ∣ u+1 := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    have ho : u%2 = 1 := h 0 (by omega)
    have ht := ih (u := shortcut u) (fun i hi => by
      rw [← iterate_succ_apply]
      exact h (i+1) (by omega))
    have he : 3*(u+1) = 2*(shortcut u+1) := by
      have hh := twice_shortcut u
      rw [ho,pow_one] at hh
      omega
    apply ((by decide : Nat.Coprime 2 3).pow_left (m+1)).dvd_of_dvd_mul_left
    rw [he,pow_succ']
    exact Nat.mul_dvd_mul_left _ ht

theorem prefix_even_divisor {b u : ℕ} (h : ∀ i < b, shortcut^[i] u % 2 = 0) :
    2^b ∣ u := by
  induction b generalizing u with
  | zero => simp
  | succ b ih =>
    have ho : u%2 = 0 := h 0 (by omega)
    have ht := ih (u := shortcut u) (fun i hi => by
      rw [← iterate_succ_apply]
      exact h (i+1) (by omega))
    have hh := twice_shortcut u
    rw [ho,pow_zero,one_mul,add_zero] at hh
    rw [pow_succ',← hh]
    exact Nat.mul_dvd_mul_left _ ht

/-- A single full residue class realizes the specified prefix and both runs. -/
theorem prescribed_run_class {p : ℕ} (w : Fin p → Fin 2) (m b : ℕ) :
    ∃ r : Fin (2^(p+m+b)), ∀ n : ℕ, n % 2^(p+m+b) = r.val →
      inputWord p n = w ∧ 2^m ∣ shortcut^[p] n+1 ∧
      2^b ∣ shortcut^[m] (shortcut^[p] n) := by
  let W : Fin (p+m+b) → Fin 2 := fun i =>
    if h : i.val < p then w ⟨i.val,h⟩ else if i.val < p+m then 1 else 0
  obtain ⟨r,hr⟩ := (affine_word_bijective (p+m+b) 0 0).surjective W
  change inputWord _ (0+3^0*r.val) = W at hr
  rw [pow_zero,one_mul,zero_add] at hr
  refine ⟨r,?_⟩
  intro n hn
  have he : inputWord (p+m+b) n = W :=
    (inputWord_eq_iff.mpr (show n ≡ r.val [MOD 2^(p+m+b)] from
      hn.trans (Nat.mod_eq_of_lt r.isLt).symm)).trans hr
  refine ⟨?_,prefix_odd_divisor ?_,prefix_even_divisor ?_⟩
  · funext i
    have hh := congrFun he ⟨i.val,by omega⟩
    simpa only [W,dite_eq_left i.isLt,inputWord] using hh
  · intro i hi
    have hh := congrArg Fin.val (congrFun he ⟨i+p,by omega⟩)
    rw [← iterate_add_apply]
    simpa [inputWord,W,show ¬ i+p < p by omega,show i+p < p+m by omega] using hh
  · intro i hi
    have hh := congrArg Fin.val (congrFun he ⟨i+m+p,by omega⟩)
    rw [← iterate_add_apply,← iterate_add_apply]
    simpa [inputWord,W,show ¬ i+m+p < p by omega,show ¬ i+m+p < p+m by omega] using hh

end FormalDerivativeCollatz.Coupling
