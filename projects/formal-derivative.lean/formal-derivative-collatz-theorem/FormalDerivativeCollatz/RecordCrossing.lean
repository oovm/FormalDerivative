import FormalDerivativeCollatz.RecordBudget

/-! Test only a finite band of odd inputs. A future visit at or below
the lower cut, or a contracting prefix, suffices for that input. -/

namespace FormalDerivativeCollatz

open Filter Function Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {x a : ℕ → ℕ} {m d : ℕ → ℝ} {p B : ℕ}

def ClearRecordBand (p B : ℕ) : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) → (∀ i, Odd (x i)) →
    32^p ≤ x 0 → x 0 ≤ B →
    (∃ r, prefixSlope a r < 1) ∨ ∃ r > 0, x r ≤ max (2*32^p) (x 0)

def CofinalRecordBands : Prop :=
  ∀ N : ℕ, ∃ p B : ℕ, N < p ∧ 2*32^p < B ∧
    992*(31/32:ℝ)^p < log B - log (↑(2*32^p : ℕ)) ∧ ClearRecordBand p B

private theorem last_cut (hm : Monotone m) (ht : Tendsto m atTop atTop)
    {A : ℝ} (hA : m 0 ≤ A) : ∃ i, m i ≤ A ∧ A < m (i+1) := by
  have he : ∃ j, A < m j := (ht.eventually (eventually_gt_atTop A)).exists
  have hh := Nat.find_spec he
  have hp : 0 < Nat.find he := by
    by_contra! h
    exact hh.not_ge ((hm h).trans hA)
  refine ⟨Nat.find he - 1,le_of_not_gt (Nat.find_min he (by omega)),?_⟩
  rwa [Nat.sub_add_cancel hp]

private theorem log_nat_reflect {u v : ℕ} (hv : 0 < v)
    (h : log u ≤ log v) : u ≤ v := by
  by_contra! hlt
  exact h.not_gt (log_lt_log (by exact_mod_cast hv) (by exact_mod_cast hlt))

theorem escape_crossing_budget (h : ∀ k, 2^a k*x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (hi : Injective x)
    (hstart : x 0 < 2*32^p) (hb : 2*32^p < B) (hc : ClearRecordBand p B) :
    log B - log (↑(2*32^p : ℕ)) < 992*(31/32:ℝ)^p := by
  obtain ⟨m,d,hm,hd,ht,_⟩ := escape_log_floors h ho hi
  let A : ℕ := 2*32^p
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := hA.trans hb
  have hx (k : ℕ) : 0 < x k := by have := Nat.odd_iff.mp (ho k); omega
  have h0 : m 0 ≤ log A := ((hm 0).2 0 le_rfl).trans
    (log_le_log (by exact_mod_cast hx 0) (by exact_mod_cast hstart.le))
  have hab : log A < log B := log_lt_log (by exact_mod_cast hA) (by exact_mod_cast hb)
  obtain ⟨i,hil,hiu⟩ := last_cut hm.mono ht h0
  obtain ⟨j,hjl,hju⟩ := last_cut hm.mono ht (h0.trans hab.le)
  have hij : i ≤ j := le_of_not_gt fun hji =>
    hju.not_ge ((hm.mono (show j+1 ≤ i by omega)).trans (hil.trans hab.le))
  have ha (k : ℕ) (hk : i+1 ≤ k) : A < x k := by
    have hh : log A < log (x k) := hiu.trans_le ((hm (i+1)).2 k hk)
    exact lt_of_not_ge fun hl => hh.not_ge (log_le_log (by exact_mod_cast hx k)
      (by exact_mod_cast hl))
  have hp (k : ℕ) (hk : i ≤ k) : 32^p ≤ x k := by
    rcases hk.eq_or_lt with rfl|hlt
    · have hn := ha (i+1) le_rfl
      have he := Nat.mul_le_mul_right (x (i+1)) (Nat.le_self_pow
        (shortcut_odd_run (ho i) (h i) (ho _)).1.ne' 2)
      rw [h] at he
      unfold A at hn
      omega
    · have hn := ha k hlt
      unfold A at hn
      omega
  have flat (k : ℕ) (hk : i ≤ k) (hkj : k ≤ j) : d (k+1) = d k := by
    by_contra hne
    have hlt := (hd.mono (Nat.le_succ k)).lt_of_ne (Ne.symm hne)
    have hdiff : m k - d k ≤ m (k+1) - d (k+1) :=
      hm.gap_mono hd (addition_log_mono h ho) (Nat.le_succ k)
    have hact : m k < m (k+1) := by linarith
    have hmk := hm.active hact
    have hsmall : x k ≤ B := log_nat_reflect hB
      (hmk.symm.le.trans ((hm.mono hkj).trans hjl))
    have hs : ∀ t, 2^a (k+t)*x (k+(t+1)) = 3*x (k+t)+1 :=
      fun t => by rw [← add_assoc]; exact h _
    rcases hc (fun t => x (k+t)) (fun t => a (k+t)) hs (fun _ => ho _)
        (hp k hk) hsmall with hcon|⟨r,hr,hrx⟩
    · exact hne (contraction_flat hd hcon)
    · have hlg : log (x k) < log (x (k+r)) :=
        hmk.symm.le.trans_lt (hact.trans_le ((hm (k+1)).2 _ (by omega)))
      have hgt : x k < x (k+r) := lt_of_not_ge fun hle =>
        hlg.not_ge (log_le_log (by exact_mod_cast hx _) (by exact_mod_cast hle))
      change x (k+r) ≤ max A (x k) at hrx
      exact (max_lt (ha (k+r) (by omega)) hgt).not_ge hrx
  have eq (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j+1) : d k = d i := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (flat k hk (by omega)).trans (ih (by omega))
  have hbound := (record_gap_budget h ho hi hm hd hp (show i ≤ j+1 by omega)).2
  rw [eq (j+1) (by omega) le_rfl,sub_self,sub_zero] at hbound
  change log B - log A < _
  linarith only [hju,hil,hbound]

theorem no_escape_iff_cofinal_record_bands : NoSummableEscape ↔ CofinalRecordBands := by
  constructor
  · intro hn N
    let p := N+1
    let A := 2*32^p
    obtain ⟨B,hB⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (exp (log (A:ℝ) + 992*(31/32:ℝ)^p)))).exists
    have hh := log_lt_log (exp_pos _) hB
    rw [log_exp] at hh
    have hA : 0 < A := by unfold A; positivity
    have hi : log A < log B := by
      have : 0 < 992*(31/32:ℝ)^p := by positivity
      linarith
    have hb : A < B := lt_of_not_ge fun hle =>
      hi.not_ge (log_le_log (exp_pos _ |>.trans hB) (by exact_mod_cast hle))
    exact ⟨p,B,Nat.lt_succ_self _,hb,by change _ < log B - log A; linarith,
      fun _ _ h ho _ _ => Or.inl (contracting_prefix_of_no_escape hn h ho zero_lt_one)⟩
  · intro hc x a h ho hs
    obtain ⟨p,B,hp,hb,hw,hclear⟩ := hc (x 0)
    have hstart : x 0 < 2*32^p := by
      have := Nat.lt_two_pow_self (n := p)
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 32) p
      omega
    exact hw.not_ge (escape_crossing_budget h ho
      ((injective_iff_inverse_slope_summable h ho).mpr hs) hstart hb hclear).le

theorem integerCollatz_iff_record_bands_and_cycles :
    IntegerCollatz ↔ CofinalRecordBands ∧ OnlyUnitCycle := by
  rw [integerCollatz_iff_escape_and_cycles,no_escape_iff_cofinal_record_bands]

end FormalDerivativeCollatz
