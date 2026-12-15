import FormalDerivativeCollatz.CoupledTargetFamily

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem target_integer_interval {X y k : ℕ} (hx : 0 < X) (hk : 12 ≤ k) (hy : X < y)
    (h : (y:ℝ) < X * exp (6/k)) : y ≤ 2*X ∧ k*y ≤ (k+12)*X := by
  have hp := hx.trans hy
  have hl := log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  have hm : ((y:ℝ)-X)/y < 6/k :=
    (log_width hx hy.le).1.trans_lt (by linarith only [hl])
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hm
  have hq : (12:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (y:ℝ) ≤ 2*X := by
    have ht := mul_le_mul_of_nonneg_left hq
      (sub_nonneg.mpr (by exact_mod_cast hy.le : (X:ℝ) ≤ y))
    linarith only [ht,hm]
  have hu : (k:ℝ)*y ≤ (k+12)*X := by linarith only [hs,hm]
  exact ⟨by exact_mod_cast hs,by exact_mod_cast hu⟩

def UnmergedEdge (L u : ℕ) : Prop :=
  ∀ l ≤ L, ∀ m ≤ L, shortcut^[l] u ≠ shortcut^[m] (u+1)

def HighContact (R L u v : ℕ) : Prop :=
  ∃ x y l m : ℕ, (x = u ∨ x = u+1) ∧ (y = v ∨ y = v+1) ∧
    l ≤ L ∧ m ≤ L ∧ GridWindow R x l ∧ GridWindow R y m ∧ l-m+(m-l) < R.sqrt ∧
      shortcut^[l] x = shortcut^[m] y

/-- Only entries with index below sqrt(R)/8 are read. All orbit tests stop at L. -/
def EdgePacking (X L : ℕ) (u : ℕ → ℕ) : Prop :=
  let R := gridOrder X
  let k := meshOrder X
  let b := R.sqrt/8
  (∀ i < b, X < u i ∧ u i+1 ≤ 2*X ∧ k*(u i+1) ≤ (k+12)*X ∧ UnmergedEdge L (u i)) ∧
    (∀ i < b, ∀ j < b, i ≠ j → ¬HighContact R L (u i) (u j))

theorem failure_edge_packings (hf : ¬IntegerCollatz) :
    ∀ᶠ X : ℕ in atTop, ∃ u, ∀ L, EdgePacking X L u := by
  filter_upwards [failure_prescribed_targets hf,tendsto_atTop.mp meshOrder_tendsto 12,
    eventually_ge_atTop 1] with X hf' hk hx
  obtain ⟨u,hu,hs⟩ := hf' (fun _ => (X:ℝ)) (fun _ _ => ⟨le_rfl,by linarith⟩)
  refine ⟨u,fun L => ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨ha,hb,hc,hd,_⟩ := hu i hi
    have ht : X < u i := by exact_mod_cast ha
    obtain ⟨h₁,h₂⟩ := target_integer_interval hx hk (by omega : X < u i+1) hb
    refine ⟨ht,h₁,h₂,?_⟩
    intro l _ m _ he
    apply hc
    rw [hits_shortcut (u i) l,he,← hits_shortcut]
    exact hd
  · intro i hi j hj hn he
    obtain ⟨x,y,l,m,h₁,h₂,_,_,hl,hm,ht,hxy⟩ := he
    exact hn (hs i hi j hj x y l m h₁ h₂ hl hm ht hxy).1

end FormalDerivativeCollatz.Coupling
