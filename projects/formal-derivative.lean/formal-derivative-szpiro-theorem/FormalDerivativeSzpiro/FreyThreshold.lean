import FormalDerivativeSzpiro.LiftLoss

/-! Recover the full excess of the power family, with constants independent
of the exponent. The comparison is in both directions, not just necessary. -/
namespace FormalDerivative.Szpiro.FreyPowers
open scoped Classical

def OnFrey (k : ℕ) (T : PrimitiveDifference) : Prop :=
  ∃ u v : ℤ, T.A = u^3 ∧ T.B = v^2 ∧
    T.C.natAbs = 27*(3*6^k)^2*(value (k+1))^2

theorem onFrey_exists (k : ℕ) : ∃ T, OnFrey k T := by
  have hm : 3 ≤ 3*6^k := Nat.le_mul_of_pos_right _ (by positivity)
  have he : value (k+1)+1 = 2*(3*6^k) := by
    unfold value
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), pow_succ]
    ring
  obtain ⟨T,u,v,ha,hb,hc⟩ := frey_data hm (dvd_mul_right 3 _) he
  exact ⟨T,u,v,ha,hb,hc⟩

theorem OnFrey.windows {k : ℕ} {T : PrimitiveDifference} (ht : OnFrey k T) :
    value (k+1)^4 ≤ T.C.natAbs ∧ T.C.natAbs ≤ 27*value (k+1)^4 ∧
    radical (k+1) ≤ absRad T.C ∧ absRad T.C ≤ 6*radical (k+1) := by
  let m := 3*6^k
  let N := value (k+1)
  have hm : 3 ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have hn : 0 < N := value_pos (by omega)
  have he : N+1 = 2*m := by
    unfold N value m
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), pow_succ]
    ring
  obtain ⟨u,v,_,_,hc⟩ := ht
  change T.C.natAbs = 27*m^2*N^2 at hc
  have hsub : T.C.natAbs.primeFactors ⊆ (6:ℕ).primeFactors ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [hc, hp.dvd_mul, hp.dvd_mul] at hd
    have h6 (h : p ∣ 3) : p ∈ (6:ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,dvd_trans h (by decide),by decide⟩
    apply Finset.mem_union.mpr
    rcases hd with (h|h)|h
    · rw [show 27 = 3^3 by decide] at h
      exact .inl (h6 (hp.dvd_of_dvd_pow h))
    · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h|h
      · exact .inl (h6 h)
      · exact .inl (Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow h,by decide⟩)
    · exact .inr (Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow h,hn.ne'⟩)
  refine ⟨?_,?_,?_,?_⟩
  · change N^4 ≤ _
    rw [hc, show N^4 = N^2*N^2 by ring]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (show N ≤ 2*m by omega) 2).trans
      (by nlinarith))
  · change _ ≤ 27*N^4
    rw [hc, show 27*N^4 = 27*N^2*N^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · apply Nat.le_of_dvd (absRad_pos _)
    apply Finset.prod_dvd_prod_of_subset
    apply Nat.primeFactors_mono _ (Int.natAbs_ne_zero.mpr T.hc)
    rw [hc]
    exact dvd_mul_of_dvd_right (dvd_pow_self N (by decide : 2 ≠ 0)) _
  · apply Nat.le_of_dvd (Nat.mul_pos (by decide) (radical_pos _))
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
    have hu := Finset.prod_union_inter (s₁ := (6:ℕ).primeFactors) (s₂ := N.primeFactors)
      (f := fun p => p)
    exact hd.trans ((dvd_mul_right _ _).trans (hu ▸
      Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd 6) (dvd_refl (radical (k+1)))))

noncomputable def lossExcess (L : ℝ) (n : ℕ) : ℝ :=
  L*(Real.log (baseLoss n) + Real.log (exponentPart n)) - (L-4)*Real.log (value n)

theorem loss_eq {n : ℕ} (hn : 0 < n) (L : ℝ) :
    lossExcess L n = 4*Real.log (value n) - L*Real.log (radical n) := by
  have hr := radical_pos n
  have hi := exponentPart_pos n
  have hw := baseLoss_pos n
  have he : (value n : ℝ) = (radical n : ℝ) * exponentPart n * baseLoss n :=
    by exact_mod_cast value_split hn
  unfold lossExcess
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity)]
  ring

theorem OnFrey.compare {k : ℕ} {T : PrimitiveDifference} (ht : OnFrey k T)
    {L : ℝ} (hL : 6 ≤ L) :
    lossExcess L (k+1) - L*Real.log 6 ≤ T.excess L ∧
      T.excess L ≤ lossExcess L (k+1) + Real.log 27 := by
  obtain ⟨hc,hc',hr,hr'⟩ := ht.windows
  obtain ⟨u,v,ha,hb,_⟩ := ht
  have hn := value_pos (show 0 < k+1 by omega)
  have hR := radical_pos (k+1)
  have hD := absRad_pos T.C
  have hC := Int.natAbs_pos.mpr T.hc
  have a : Real.log ((value (k+1) : ℝ)^4) ≤ Real.log T.C.natAbs :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have b : Real.log T.C.natAbs ≤ Real.log (27*(value (k+1) : ℝ)^4) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc')
  have c : Real.log (radical (k+1)) ≤ Real.log (absRad T.C) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hr)
  have d : Real.log (absRad T.C) ≤ Real.log (6*(radical (k+1) : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hr')
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at b
  rw [Real.log_mul (by norm_num) (by positivity)] at d
  rw [Real.log_pow] at a
  norm_num only [Nat.cast_ofNat] at a b
  rw [T.pure_excess ha hb, loss_eq (by omega)]
  have h0 : 0 ≤ L := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left d h0]
  · linarith [mul_le_mul_of_nonneg_left c h0]

def FamilyBound (L : ℝ) : Prop :=
  ∃ B : ℝ, ∀ (k : ℕ) (T : PrimitiveDifference), OnFrey k T →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j / 1728 = T.z → totalExcess L E ≤ B

theorem family_iff_loss {L : ℝ} (hL : 6 ≤ L) :
    FamilyBound L ↔ ∃ B : ℝ, ∀ n : ℕ, 0 < n → lossExcess L n ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B + (∑ᶠ p, exceptionalCost L p) + L*Real.log 6, ?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨T,ht⟩ := onFrey_exists k
    obtain ⟨E,hE,he,hl⟩ := T.lift_le
    have h := (ht.compare hL).1.trans ((hl L hL).trans
      (add_le_add_left (hB k T ht E he) _))
    exact sub_le_iff_le_add.mp h
  · rintro ⟨B,hB⟩
    refine ⟨B + Real.log 27 + ∑ᶠ p, exceptionalCost L p, ?_⟩
    intro k T ht E hE he
    exact (T.curve_le L hL E he).trans (add_le_add_left ((ht.compare hL).2.trans
      (add_le_add_left (hB _ (Nat.succ_pos k)) _)) _)

end FormalDerivative.Szpiro.FreyPowers
