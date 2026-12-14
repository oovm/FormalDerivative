import FormalDerivativeCollatz.DelayedSeed

/-! A finite control for the escape tree: every leaf passes the same
section and height tests and remains above its power threshold well past
the merge, but one later value witnesses descent for the whole tree. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {q r s n y u w : ℕ}

set_option exponentiation.threshold 800 in
private theorem room_for_leaves (hr : 256*r ≤ q) :
    2^(3*q+7*r) ≤ 9^q := by
  have h : 2^(3*(256*r)+7*r) ≤ 9^(256*r) := by
    rw [← mul_assoc,← add_mul,pow_mul,pow_mul]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ 2^(49*16) := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ 9^(16*16) := by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^(3*(256*r)+7*r)*8^(q-256*r) := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add]
      congr 1
      omega
    _ ≤ 9^(256*r)*9^(q-256*r) := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hr]

theorem PreimageInterval.delayed_section (h : PreimageInterval y r s n)
    (hq : 256 ≤ q) (hr : 256*r ≤ q)
    (ha : 3^r*2^(3*q) < y) (hb : q*(y+1) ≤ (q+1)*(3^r*2^(3*q))) :
    DyadicSection n ∧ 2^(3*q) ≤ n ∧ n < 2*9^q := by
  let b := 2^(3*q+s)
  have hs := h.high
  have hl : b ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^r)
    calc
      _ = 2^s*(3^r*2^(3*q)) := by unfold b; rw [pow_add]; ac_rfl
      _ ≤ 2^s*(y-1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3^r*n := h.left.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hu : q*n ≤ (q+1)*b := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^r)
    calc
      _ = q*(3^r*n) := by ac_rfl
      _ ≤ q*(2^s*y) := Nat.mul_le_mul_left _ h.right
      _ = 2^s*(q*y) := by ac_rfl
      _ ≤ 2^s*((q+1)*(3^r*2^(3*q))) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left q (Nat.le_succ y)).trans hb)
      _ = _ := by unfold b; rw [pow_add]; ac_rfl
  have hoff : q*(n-b) ≤ b := by
    rw [Nat.mul_sub]
    rw [add_mul,one_mul] at hu
    exact Nat.sub_le_iff_le_add.mpr (hu.trans_eq (add_comm _ _))
  have hlt : n < 2*b := by
    have hh := (Nat.mul_le_mul_right (n-b) (show 2 ≤ q by omega)).trans hoff
    have : 0 < b := by unfold b; positivity
    omega
  have hlog : Nat.log 2 n = 3*q+s :=
    Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ']; exact hlt)
  refine ⟨⟨h.odd,h.unit,?_⟩,le_trans (Nat.pow_le_pow_right (by decide)
    (show 3*q ≤ 3*q+s by omega)) hl,hlt.trans_le (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs (3*q))).trans
        (room_for_leaves hr)))⟩
  intro j _ hj hjn
  have hp := hj.pos
  have hj' : j ≤ 3*q+s := by
    rw [← hlog]
    exact Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hjn)
  rw [dyadicBase,hlog]
  change j*(n-b) < 12*b
  have hh := Nat.mul_le_mul_right (n-b) (show j ≤ 4*q by omega)
  rw [mul_assoc] at hh
  have : 0 < b := by unfold b; positivity
  omega

private theorem delayed_drop_bound (hq : 256 ≤ q) (hr : 256*r ≤ q)
    (hb : q*(y+1) ≤ (q+1)*(3^r*2^(3*q)))
    (hy : y+1 = 2^(q+1)*u) (hw : 3^(q+1)*u = 1 + 2^(2*q-q/4-1)*w) :
    w^5 < (2^(3*q))^4 := by
  have hu : y+1 ≤ 2*(3^r*2^(3*q)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    rw [← mul_assoc]
    exact hb.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 (k : ℕ) : 3^k ≤ 2^(2*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h : 2^(3*q-q/4)*w < 2^(5*q+2*r+3) := calc
    _ = 2^(q+1)*(2^(2*q-q/4-1)*w) := by
      rw [← mul_assoc,← pow_add,show q+1+(2*q-q/4-1) = 3*q-q/4 by omega]
    _ < 2^(q+1)*(3^(q+1)*u) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^(q+1)*(y+1) := by rw [hy]; ac_rfl
    _ ≤ 2^(2*(q+1))*(2*(2^(2*r)*2^(3*q))) :=
      Nat.mul_le_mul (h3 _) (hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h3 _))))
    _ = _ := by
      rw [← pow_add (2:ℕ) (2*r),← pow_succ',← pow_add]
      congr 1
      omega
  have hd : w < 2^(2*q+q/4+2*r+3) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(3*q-q/4))
    rw [← pow_add,show 3*q-q/4+(2*q+q/4+2*r+3) = 5*q+2*r+3 by omega]
    exact h
  refine (Nat.pow_lt_pow_left hd (by decide : 5 ≠ 0)).trans_le ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem delayed_dyadic_tree (hq : 256 ≤ q) (hr : 256*r ≤ q) (hr' : 0 < r) :
    ∃ y w : ℕ, ∃ S : Finset ℕ, S.card = 2^r ∧
      (∀ i < q, Odd (ordinary^[2*i] y) ∧ ordinary^[2*i] y < ordinary^[2*(i+1)] y) ∧
      ∀ n ∈ S, DyadicSection n ∧ treeFloor q r ≤ n ∧ n < 2*9^q ∧
        ∃ s, PreimageInterval y r s n ∧
          (∀ j ≤ s+r+2*q, treeFloor q r ≤ ordinary^[j] n ∧ (n:ℝ)^((4:ℝ)/5) < ordinary^[j] n) ∧
          ordinary^[s+r+(4*q-q/4+1)] n = w ∧ (w:ℝ) < (n:ℝ)^((4:ℝ)/5) := by
  obtain ⟨y,u,w,hu,ha,hb,hy,hw⟩ := delayed_tree_seed hq hr'
  obtain ⟨hf,hg,he⟩ := delayed_tree_run hy hw
  have ho : Odd y := by simpa using (hg 0 (by omega)).1
  obtain ⟨S,hc,hs⟩ := odd_preimage_tree ho hu r
  have hfloor : treeFloor q r ≤ y := calc
    _ ≤ 2^q*4^q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(3*q) := by rw [← mul_pow]; rw [pow_mul]; rfl
    _ ≤ 3^r*2^(3*q) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ y := ha.le
  refine ⟨y,w,S,hc,hg,fun n hn => ?_⟩
  obtain ⟨s,hp⟩ := hs n hn
  obtain ⟨hm,hl,ht⟩ := hp.delayed_section hq hr ha hb
  refine ⟨hm,hfloor.trans (hp.floor 0 (by omega)),ht,s,hp,?_,?_,?_⟩
  · intro j hj
    have hlow : y ≤ ordinary^[j] n := by
      by_cases hj' : j ≤ s+r
      · exact hp.floor _ hj'
      rw [← Nat.sub_add_cancel (show s+r ≤ j by omega),iterate_add_apply,hp.endpoint]
      exact hf _ (by omega)
    exact ⟨hfloor.trans hlow,(tree_floor_power_gap hq hr ht).trans_le
      (by exact_mod_cast hfloor.trans hlow)⟩
  · rw [add_comm (s+r),iterate_add_apply,hp.endpoint,
      show 4*q-q/4+1 = 2*q+1+(2*q-q/4-1+1) by omega,he]
  · have hd := (delayed_drop_bound hq hr hb hy hw).trans_le (Nat.pow_le_pow_left hl 4)
    apply lt_of_not_ge
    intro h
    have hh := pow_le_pow_left₀ (by positivity) h 5
    rw [← Real.rpow_mul_natCast (by positivity),show (4:ℝ)/5*↑(5:ℕ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast] at hh
    exact hd.not_ge (by exact_mod_cast hh)

end FormalDerivativeCollatz
