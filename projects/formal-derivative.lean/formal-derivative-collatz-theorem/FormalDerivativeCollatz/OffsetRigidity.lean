import FormalDerivativeCollatz.Families

/-! The normalized contribution of the marked additions determines an
equal-length positive word without assuming a shared integer input. -/
namespace FormalDerivativeCollatz
set_option autoImplicit false

theorem odd_weight_cons {a : ℕ} (ha : 0 < a) (w : List ℕ) :
    Odd (weight (a :: w)) := by
  have he : Even (2^a * weight w) := by
    rw [even_iff_two_dvd]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') _
  rw [weight_cons]
  exact ((by decide : Odd (3:ℕ)).pow).add_even he

private theorem odd_scale {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2^a * x = 2^b * y) : a = b := by
  apply pow_div_odd_unique (X := 2^a * x) (dvd_mul_right _ _) (by rw [h]; exact dvd_mul_right _ _)
  · rwa [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  · rwa [h,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem word_of_sum_weight {u v : List ℕ}
    (hu : ∀ i ∈ u, 0 < i) (hv : ∀ i ∈ v, 0 < i)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hw : weight u = weight v) :
    u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.sum_cons] at hs
      rw [weight_cons,weight_cons,hl] at hw
      have h := Nat.add_left_cancel hw
      have hu' : ∀ i ∈ u, 0 < i := fun i h => hu i (List.mem_cons_of_mem _ h)
      have hv' : ∀ i ∈ v, 0 < i := fun i h => hv i (List.mem_cons_of_mem _ h)
      have hab : a = b := by
        cases u with
        | nil =>
          have he : v = [] := List.eq_nil_of_length_eq_zero hl.symm
          simpa [he] using hs
        | cons c u =>
          cases v with
          | nil => simp at hl
          | cons d v =>
            exact odd_scale (odd_weight_cons (hu' c (by simp)) u)
              (odd_weight_cons (hv' d (by simp)) v) h
      subst b
      exact congrArg (List.cons a) (ih hu' hv' hl (Nat.add_left_cancel hs)
        (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h))

theorem normalized_offset_injective {u v : List ℕ}
    (hu : ∀ i ∈ u, 0 < i) (hv : ∀ i ∈ v, 0 < i)
    (hl : u.length = v.length)
    (he : (weight u : ℚ) / 2^u.sum = (weight v : ℚ) / 2^v.sum) : u = v := by
  have hm := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have h : 2^v.sum * weight u = 2^u.sum * weight v := by
    rw [mul_comm,mul_comm _ (weight v)]
    exact_mod_cast hm
  have hs : v.sum = u.sum := by
    cases u with
    | nil =>
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hl.symm
      simp [hv0]
    | cons a u =>
      cases v with
      | nil => simp at hl
      | cons b v =>
        exact odd_scale (odd_weight_cons (hu a (by simp)) u)
          (odd_weight_cons (hv b (by simp)) v) h
  rw [hs] at h
  exact word_of_sum_weight hu hv hl hs.symm
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h)

end FormalDerivativeCollatz
