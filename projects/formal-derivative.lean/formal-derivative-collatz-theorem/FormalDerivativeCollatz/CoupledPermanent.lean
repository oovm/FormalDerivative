import FormalDerivativeCollatz.CoupledThreshold
import FormalDerivativeCollatz.CoupledHits
import FormalDerivativeCollatz.RelativeWindows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

def Majority (R : ℕ → ℕ → Prop) (H : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ l : ℕ, 0 < l → l ≤ H → misses (R n) n l ≤ δ*l

def VisitMatch (x y : ℕ) : Prop :=
  ∀ j : ℕ, (ordinary^[j] x = 1 ↔ ordinary^[j] y = 1) ∧
    (ordinary^[j] x = 1 → ordinaryOdds j x = ordinaryOdds j y)

def CommonFuture (x y : ℕ) : Prop :=
  ∃ d : ℕ, ordinary^[d] x = ordinary^[d] y ∧ ordinaryOdds d x = ordinaryOdds d y

theorem majority_of_scales {R : ℕ → ℕ → Prop} {k H n : ℕ} {δ : ℝ}
    (hs : AllScales k H δ n)
    (hr : ∀ y ≥ n, shortcut^[k] n = shortcut^[k] y → oddSteps k n = oddSteps k y → R n y) :
    Majority R H δ n := by
  intro l hl hH
  refine le_trans ?_ (hs l hl hH)
  rw [misses_sum]
  unfold localLoss blockSum
  apply sum_le_sum
  intro t _
  split
  · next he =>
    change 1 ≤ failure k n (n+t) 0 0
    unfold failure
    split
    · next hy => exact (he (hr _ (by omega) hy.1 (Nat.add_left_cancel hy.2))).elim
    · exact le_rfl
  · exact failure_nonneg _ _ _

theorem common_prefix {x y k : ℕ} (he : shortcut^[k] x = shortcut^[k] y)
    (ho : oddSteps k x = oddSteps k y) :
    ordinary^[k+oddSteps k x] x = ordinary^[k+oddSteps k x] y ∧
      ordinaryOdds (k+oddSteps k x) x = ordinaryOdds (k+oddSteps k x) y := by
  have hy := shortcut_ordinary_counts y k
  rw [← ho] at hy
  exact ⟨(shortcut_ordinary_counts x k).1.trans (he.trans hy.1.symm),
    (shortcut_ordinary_counts x k).2.trans hy.2.symm⟩

theorem majority_visits {k H n : ℕ} {δ : ℝ} (hn : 2^k < n) (hs : AllScales k H δ n) :
    Majority VisitMatch H δ n := by
  refine majority_of_scales hs ?_
  intro y hy he ho j
  by_cases hj : j < k+oddSteps k n
  · have hx := no_early_hit hn hj.le
    have hz := no_early_hit (hn.trans_le hy) (show j ≤ k+oddSteps k y by
      rw [← ho]; exact hj.le)
    exact ⟨iff_of_false hx hz,fun hh => (hx hh).elim⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  obtain ⟨hx,hc⟩ := common_prefix he ho
  generalize k+oddSteps k n = d at hx hc ⊢
  constructor
  · rw [add_comm _ r,iterate_add_apply,iterate_add_apply,hx]
  · intro _
    rw [ordinaryOdds_concat,ordinaryOdds_concat,hc,hx]

theorem future_majority {k H n : ℕ} {δ : ℝ} (hs : AllScales k H δ n) :
    Majority CommonFuture H δ n :=
  majority_of_scales hs (fun _ _ he ho => ⟨_,common_prefix he ho⟩)

theorem color_majority {P : ℕ → Prop} (hp : OrbitInvariant P)
    {k H n : ℕ} {δ : ℝ} (hs : AllScales k H δ n) :
    Majority (fun x y => P x ↔ P y) H δ n := by
  refine majority_of_scales hs ?_
  intro y _ he ho
  rw [← hp.iterates n (k+oddSteps k n),← hp.iterates y (k+oddSteps k n),
    (common_prefix he ho).1]

/-- One and the same exceptional set works for all invariant predicates. -/
def AllColors (H : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ P : ℕ → Prop, OrbitInvariant P → Majority (fun x y => P x ↔ P y) H δ n

theorem permanent_bound : ∃ C : ℝ, 0 < C ∧ ∀ k r H a N : ℕ, 0 < H → H ≤ 2^r →
    ∀ δ : ℝ, 0 ≤ δ → Real.sqrt k * δ * misses (AllColors H δ) a N ≤
      C * Real.sqrt ((r:ℝ)+2) * (N + H + (2:ℝ)^k) := by
  obtain ⟨C,hc,hh⟩ := scale_count
  refine ⟨C,hc,fun k r H a N hx hy δ hδ => ?_⟩
  apply le_trans _ (hh k r H a N hx hy δ hδ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold misses
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,fun hs => hf (fun _ hp => color_majority hp hs)⟩

end

end FormalDerivativeCollatz.Coupling
