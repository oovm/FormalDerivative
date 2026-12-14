import FormalDerivativeCollatz.SeedAncestry
import FormalDerivativeCollatz.SeedStabilization

/-! Every finite passing segment extends backwards to exactly one
primitive seed. The primitive start and depth are independent of
the length of continuation being tested. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {m k : ℕ}

def SeedOrigin (m v j : ℕ) : Prop :=
  SeedRoot v ∧ SeedPrefix v j ∧ seedPath v j = m

theorem SeedPrefix.origin (h : SeedPrefix m k) :
    ∃ v j, SeedRoot v ∧ SeedPrefix v (j+k) ∧ seedPath v j = m := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    by_cases hm : SeedRoot m
    · exact ⟨m,0,hm,by simpa using h,rfl⟩
    have hp := h.1
    unfold SeedRoot at hm
    push Not at hm
    by_cases hd : 9 ∣ m
    · obtain ⟨d,he⟩ := hd
      obtain ⟨v,j,hr,hv,hj⟩ := ih (8*d) (by omega) (h.prepend_short he)
      refine ⟨v,j+1,hr,by rw [show j+1+k = j+(k+1) by omega]; exact hv,?_⟩
      rw [seedPath_step,hj]
      omega
    · have ht := hm hd
      let d := 8*m/81
      have he : 8*m = 81*d+1 := by unfold d; omega
      obtain ⟨v,j,hr,hv,hj⟩ := ih (8*d) (by omega) (h.prepend_long he)
      refine ⟨v,j+2,hr,by rw [show j+2+k = j+(k+2) by omega]; exact hv,?_⟩
      have he1 : seedPath v (j+1) = 9*d := by rw [seedPath_step,hj]; omega
      rw [show j+2 = j+1+1 by omega,seedPath_step,he1]
      omega

theorem SeedOrigin.unique {v w i j : ℕ} (h : SeedOrigin m v i) (g : SeedOrigin m w j) :
    v = w ∧ i = j := by
  have he := h.2.2.trans g.2.2.symm
  obtain ⟨hj,hw⟩ := h.1.meeting g.2.1 he
  have hi := (g.1.meeting h.2.1 he.symm).1
  rw [show i-j = 0 by omega] at hw
  exact ⟨hw.symm,le_antisymm hi hj⟩

theorem SeedOrigin.extend {v j : ℕ} (g : SeedOrigin m v j) (h : SeedPrefix m k) :
    SeedPrefix v (j+k) := by
  obtain ⟨w,i,hr,hw,he⟩ := h.origin
  have hf : SeedOrigin m w i := ⟨hr,hw.shorten (by omega),he⟩
  obtain ⟨rfl,rfl⟩ := g.unique hf
  exact hw

theorem seed_origin_all (h : ∀ k, SeedPrefix m k) :
    ∃ v j, SeedOrigin m v j ∧ ∀ l, SeedPrefix v l := by
  obtain ⟨v,j,hr,hv,he⟩ := (h 0).origin
  have hg : SeedOrigin m v j := ⟨hr,hv,he⟩
  exact ⟨v,j,hg,fun l => (hg.extend (h l)).shorten (by omega)⟩

end FormalDerivativeCollatz
