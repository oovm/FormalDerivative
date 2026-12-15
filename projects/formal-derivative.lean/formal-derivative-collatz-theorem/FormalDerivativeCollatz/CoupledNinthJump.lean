import FormalDerivativeCollatz.CoupledNinthIndex

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ninthIndex_constant_iff (x a : ℕ) :
    (∀ᶠ m : ℕ in atTop, ninthIndex m x = a) ↔ 8*x+1 = 9^a := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := eventually_atTop.1 h
    let k := m+x+ninthSum a+1
    have hk : k < 2^k := Nat.lt_pow_self (by decide)
    have hu := (ninthIndex_spec k x).2
    rw [hm k (by unfold k; omega)] at hu
    have hn := (inputWord_eq_iff.mp hu).eq_of_lt_of_lt
      (by unfold k at *; omega) (by unfold k at *; omega)
    rw [← hn,ninthSum_eq]
  · intro he
    have ha : ninthSum a = x := by have := ninthSum_eq a; omega
    filter_upwards [eventually_ge_atTop a] with m hm
    have ht : a < 2^m := hm.trans_lt (Nat.lt_pow_self (by decide))
    exact ((ninthIndex_iff m x a).mp (by rw [ha])).symm.trans (Nat.mod_eq_of_lt ht)

theorem ninthIndex_jumps {x : ℕ} (h : ∀ a : ℕ, 8*x+1 ≠ 9^a) (B : ℕ) :
    ∃ m ≥ B, ninthIndex (m+1) x = ninthIndex m x+2^m := by
  by_contra! hn
  apply h (ninthIndex B x)
  apply (ninthIndex_constant_iff x _).mp
  filter_upwards [eventually_ge_atTop B] with m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact ((ninthIndex_step m x).resolve_right (hn m hm)).trans ih

theorem ninthIndex_expensive {x : ℕ} (h : ∀ a : ℕ, 8*x+1 ≠ 9^a) (B : ℕ) :
    ∃ m ≥ B, ∀ a : ℕ, inputWord (m+1) (ninthSum a) = inputWord (m+1) x → 2^m ≤ a := by
  obtain ⟨m,hm,hj⟩ := ninthIndex_jumps h B
  refine ⟨m,hm,?_⟩
  intro a ha
  have he := (ninthIndex_iff (m+1) x a).mp ha
  have ht := Nat.mod_le a (2^(m+1))
  omega

end FormalDerivativeCollatz.Coupling
