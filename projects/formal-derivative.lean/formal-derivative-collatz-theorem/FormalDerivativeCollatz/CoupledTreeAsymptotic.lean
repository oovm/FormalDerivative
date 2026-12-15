import FormalDerivativeCollatz.CoupledTreeOrigin
import FormalDerivativeCollatz.JoinLag

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real Filter Topology

theorem originMin_fork_inj {x : ℕ} (hi : Injective (fun t : ℕ => shortcut^[t] x)) :
    Set.InjOn (fun t => originMin (3*shortcut^[t] x+1))
      {t : ℕ | shortcut^[t] x % 2 = 1} := by
  have hs := escape_spine hi
  have hf (i : ℕ) (ho : shortcut^[i] x % 2 = 1) :
      ∃ k : ℕ, FirstEntry (Set.range (fun t : ℕ => shortcut^[t] x))
        (originMin (3*shortcut^[i] x+1)) k (shortcut (shortcut^[i] x)) := by
    obtain ⟨_, a, he⟩ := originMin_spec (Nat.succ_pos (3*shortcut^[i] x))
    have hm : shortcut^[i] x ∈ Set.range (fun t : ℕ => shortcut^[t] x) := ⟨i,rfl⟩
    obtain ⟨hw, hz⟩ := hs.odd_side hm ho
    exact ⟨a+1, hs.first hw he hz (hs.step hm)⟩
  intro i hoi j hoj he
  obtain ⟨a, ha⟩ := hf i hoi
  obtain ⟨b, hb⟩ := hf j hoj
  change originMin (3*shortcut^[i] x+1) = originMin (3*shortcut^[j] x+1) at he
  rw [he] at ha
  exact hi (odd_predecessor_inj hoi hoj (ha.unique hb).2)

theorem originMin_fork_tendsto {x : ℕ} (hi : Injective (fun t : ℕ => shortcut^[t] x))
    {f : ℕ → ℕ} (hf : Injective f) (ho : ∀ i, shortcut^[f i] x % 2 = 1) :
    Tendsto (fun i => originMin (3*shortcut^[f i] x+1)) atTop atTop :=
  Injective.nat_tendsto_atTop (fun i j he =>
    hf (originMin_fork_inj hi (show shortcut^[f i] x % 2 = 1 from ho i)
      (show shortcut^[f j] x % 2 = 1 from ho j) he))

theorem originMin_error_tendsto {w : ℕ → ℕ} (hw : ∀ i, 0 < w i)
    (hm : Tendsto (fun i => originMin (w i)) atTop atTop) :
    Tendsto (fun i => log (w i) - log (originMin (w i)) - bestGain (w i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p, hp⟩ := joinError_small hε
  filter_upwards [hm.eventually (eventually_ge_atTop (32^p))] with i hi
  obtain ⟨hl, hu⟩ := originMin_sandwich (hw i) hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hl]
  exact hu.trans_lt hp

theorem originMin_ratio_tendsto {w : ℕ → ℕ} (hw : ∀ i, 0 < w i)
    (hm : Tendsto (fun i => originMin (w i)) atTop atTop) :
    Tendsto (fun i => (originMin (w i) : ℝ) * treeWeight (w i) 1) atTop (𝓝 1) := by
  have h := (originMin_error_tendsto hw hm).neg.rexp
  rw [neg_zero, exp_zero] at h
  apply h.congr'
  filter_upwards with i
  have hp := (originMin_spec (hw i)).1
  change exp (-(log (w i) - log (originMin (w i)) - bestGain (w i))) = _
  rw [show -(log (w i) - log (originMin (w i)) - bestGain (w i)) =
    log (originMin (w i)) + (bestGain (w i) - log (w i)) by ring,
    exp_add, exp_log (by positivity), treeWeight, one_mul]

end FormalDerivativeCollatz.Coupling
