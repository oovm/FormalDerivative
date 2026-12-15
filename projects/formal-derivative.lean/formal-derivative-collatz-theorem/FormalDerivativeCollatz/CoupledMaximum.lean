import FormalDerivativeCollatz.CoupledDrift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! The sublevel sets are finite, including the whole exceptional region
of the drift. No compactness assumption on the countable state space. -/

theorem potential_nonneg (s : Gap) : 0 ≤ potential s :=
  (add_nonneg (Nat.cast_nonneg _) (weight_nonneg s)).trans (potential_lower s)

theorem potential_box (B : ℝ) :
    ∃ S : Finset Gap, ∀ s, potential s ≤ B → s ∈ S := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have levels (d : ℕ) : ∃ M : ℕ, ∀ e : ℤ, potential (d,e) ≤ B → e.natAbs ≤ M := by
    obtain ⟨M,hM⟩ := exists_nat_gt ((B / scale d)^2 * 3^d)
    refine ⟨M, fun e he => ?_⟩
    have h := potential_lower (d,e)
    change (d:ℝ) + scale d * size d e ≤ _ at h
    have hl : size d e ≤ B / scale d := by
      rw [le_div_iff₀ (scale_pos d),mul_comm]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg d)).trans (h.trans he)
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _ _) hl 2)
      (by positivity : (0:ℝ) ≤ 3^d)
    rw [size_sq] at hu
    exact_mod_cast hu.trans hM.le
  choose M hm using levels
  refine ⟨(range n).biUnion fun d =>
    (Icc (-(M d:ℤ)) (M d:ℤ)).image (fun e => (d,e)), ?_⟩
  rintro ⟨d,e⟩ he
  have h : (d:ℝ) < n :=
    ((le_add_of_nonneg_right (weight_nonneg (d,e))).trans
      ((potential_lower (d,e)).trans he)).trans_lt hn
  have hb := hm d e he
  exact mem_biUnion.mpr ⟨d,mem_range.mpr (by exact_mod_cast h),
    mem_image.mpr ⟨e,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩⟩

theorem drift_exception :
    ∃ E : Finset Gap, (0,0) ∈ E ∧ ∀ s ∉ E,
      potential (left s) + potential (right s) < 2 * potential s := by
  obtain ⟨E,hE⟩ := potential_box 300000000
  refine ⟨E,hE _ (by rw [potential_zero]; norm_num),?_⟩
  rintro ⟨d,e⟩ he
  cases d with
  | zero =>
    apply potential_drift_zero
    by_contra! hx
    apply he
    apply hE
    simpa [potential,curve,delay,weight,scale,cap,joint] using hx
  | succ d => exact potential_drift_pos _ _ (Nat.succ_pos _)

theorem harmonic_zero (h : Gap → ℝ) (hn : ∀ s, 0 ≤ h s) (hu : ∀ s, h s ≤ 1)
    (h0 : h (0,0) = 0) (hav : ∀ s, h (left s) + h (right s) = 2 * h s) :
    ∀ s, h s = 0 := by
  classical
  obtain ⟨E,hz,he⟩ := drift_exception
  obtain ⟨u,_,hmax⟩ := E.exists_max_image h ⟨_,hz⟩
  have hbd (η : ℝ) (hp : 0 < η) (s : Gap) : h s - η * potential s ≤ h u := by
    let g := fun t => h t - η * potential t
    obtain ⟨S,hs⟩ := potential_box (1/η)
    have hsz := hs (0,0) (by rw [potential_zero]; positivity)
    obtain ⟨v,_,hv⟩ := S.exists_max_image g ⟨_,hsz⟩
    have hm (w : Gap) : g w ≤ g v := by
      by_cases hw : potential w ≤ 1/η
      · exact hv w (hs w hw)
      have h' := (div_lt_iff₀ hp).mp (lt_of_not_ge hw)
      refine le_trans ?_ (hv _ hsz)
      dsimp [g]
      rw [potential_zero,h0]
      linarith only [hu w,h']
    have hmem : v ∈ E := by
      by_contra hh
      have hl := hm (left v)
      have hr := hm (right v)
      dsimp [g] at hl hr
      linarith only [hl,hr,hav v,mul_lt_mul_of_pos_left (he v hh) hp]
    exact (hm s).trans ((sub_le_self _ (mul_nonneg hp.le (potential_nonneg v))).trans
      (hmax v hmem))
  have hall (s : Gap) : h s ≤ h u := by
    by_contra! hlt
    let η := (h s - h u)/(potential s + 1)
    have hd : 0 < potential s + 1 := by linarith only [potential_nonneg s]
    have hp : 0 < η := div_pos (sub_pos.mpr hlt) hd
    have heq : η * (potential s + 1) = h s - h u := div_mul_cancel₀ _ hd.ne'
    linarith only [heq,hbd η hp s,hp]
  have hc : Closed (fun s => h s = h u) := by
    intro s hs
    change h s = h u at hs
    constructor <;> change h _ = h u <;>
      linarith only [hav s,hs,hall (left s),hall (right s)]
  have heq : h (0,0) = h u := closed_contains_zero hc (s := u) rfl
  exact fun s => le_antisymm ((hall s).trans (heq.symm.trans h0).le) (hn s)

end FormalDerivativeCollatz.Coupling
