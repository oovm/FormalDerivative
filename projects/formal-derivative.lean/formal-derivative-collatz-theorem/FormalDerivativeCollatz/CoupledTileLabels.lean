import FormalDerivativeCollatz.CoupledTileStable

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Two small inputs which stay apart must differ in every successive
    doubling interval. The interval starts before the common modulus can
    be smaller than either of the two actual inputs. -/
theorem tile_dyadic_hits {x y h k : ℕ} (hx : x < 2^h) (hy : y < 2^h)
    (hne : ∀ j < h * 2^k, shortcut^[j] x ≠ shortcut^[j] y) (hh : 0 < h) :
    k ≤ ((range (h * 2^k)).filter (fun j =>
      shortcut^[j] x % 2 ≠ shortcut^[j] y % 2)).card := by
  classical
  let width (i : ℕ) := h * 2^i
  let start (i : ℕ) := width i - h
  have hbase (i : ℕ) : h ≤ width i := by
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hmono {i j : ℕ} (hij : i ≤ j) : width i ≤ width j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
  have hnext (i : ℕ) : start i + width i = start (i+1) := by
    have := hbase i
    have he : width (i+1) = width i * 2 := by unfold width; rw [pow_succ,mul_assoc]
    unfold start
    omega
  have hit (i : Fin k) : ∃ l < width i.val,
      shortcut^[l + start i.val] x % 2 ≠ shortcut^[l + start i.val] y % 2 := by
    by_contra! ha
    have hc : shortcut^[start i.val] x ≡ shortcut^[start i.val] y [MOD 2^width i.val] :=
      parity_word_mod (fun l hl => by simpa only [iterate_add_apply] using ha l hl)
    have he : start i.val + h = width i.val := Nat.sub_add_cancel (hbase _)
    have hs : start i.val < h*2^k := by
      have ht : width i.val ≤ h*2^k := hmono i.isLt.le
      omega
    apply hne _ hs
    apply hc.eq_of_lt_of_lt
    · simpa only [he] using tile_dip_tail hx (le_refl (start i.val))
    · simpa only [he] using tile_dip_tail hy (le_refl (start i.val))
  choose l hl hw using hit
  let f (i : Fin k) := l i + start i.val
  have hf : StrictMono f := by
    intro i j hij
    have ht := hmono (show i.val+1 ≤ j.val from hij)
    have hh' : start (i.val+1) ≤ start j.val := Nat.sub_le_sub_right ht _
    rw [← hnext] at hh'
    unfold f
    have := hl i
    omega
  conv => lhs; rw [← Fintype.card_fin k,← card_univ]
  refine card_le_card_of_injOn f ?_ hf.injective.injOn
  intro i _
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hw i⟩
  have ht : start (i.val+1) ≤ width k :=
    (Nat.sub_le _ _).trans (hmono i.isLt)
  rw [← hnext] at ht
  change l i + start i.val < width k
  have := hl i
  omega

/-- Read each actual odd branch with its remaining ternary multiplier.
    Zeros have zero label, including after the last odd branch. -/
def tileLabel (n x j : ℕ) : ℕ :=
  3^(oddSteps n x - oddSteps (j+1) x) * (shortcut^[j] x % 2)

theorem tile_label_offset (n x : ℕ) :
    fineOffset n x = ∑ j ∈ range n, 2^j * tileLabel n x j := by
  induction n with
  | zero => simp [fineOffset]
  | succ n ih =>
    rw [fineOffset,ih,mul_sum,sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have hm : Monotone (fun i => oddSteps i x) :=
        monotone_nat_of_le_succ (fun i => by rw [oddSteps_succ]; omega)
      have hle : oddSteps (j+1) x ≤ oddSteps n x := hm (mem_range.mp hj)
      unfold tileLabel
      have ht : oddSteps (n+1) x - oddSteps (j+1) x =
          shortcut^[n] x % 2 + (oddSteps n x - oddSteps (j+1) x) := by
        rw [oddSteps_succ n x]
        omega
      rw [ht,pow_add]
      ring
    · simp [tileLabel]

/-- Only labels with a genuinely changed time or odd rank have to be
    added back. In particular, no natural-number truncation is used. -/
theorem tile_label_correction (n x y : ℕ) :
    (fineOffset n x : ℤ) - fineOffset n y =
      ∑ j ∈ (range n).filter (fun j => tileLabel n x j ≠ tileLabel n y j),
        (2:ℤ)^j * ((tileLabel n x j : ℤ) - tileLabel n y j) := by
  rw [tile_label_offset,tile_label_offset]
  push_cast
  rw [← sum_sub_distrib]
  symm
  calc
    _ = ∑ j ∈ range n, (2:ℤ)^j * ((tileLabel n x j : ℤ) - tileLabel n y j) := by
      apply sum_subset (filter_subset _ _)
      intro j hj hn
      have he : tileLabel n x j = tileLabel n y j := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hj,h⟩)
      rw [he,sub_self,mul_zero]
    _ = _ := sum_congr rfl fun _ _ => mul_sub ..

end FormalDerivativeCollatz.Coupling
