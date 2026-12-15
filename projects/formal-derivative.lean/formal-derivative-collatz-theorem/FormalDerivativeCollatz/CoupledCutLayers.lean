import FormalDerivativeCollatz.CoupledCutShift

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 无法再沿 k 前进的两条接缝，其反向连续列不会相交。
k 可取负数，正反切换使用同一估计。 -/
theorem cutLayer_order {S : Finset ℤ} {M i j : ℕ} {u v k : ℤ}
    (hu : u+k ∉ S) (hv : ∀ a < M, v-(a:ℤ)*k ∈ S) (hj : j < M)
    (he : u-(i:ℤ)*k = v-(j:ℤ)*k) : j ≤ i := by
  by_contra! h
  have hs := hv (j-i-1) (by omega)
  have hc : ((j-i-1 : ℕ) : ℤ) = (j:ℤ)-i-1 := by omega
  have hp : v-((j:ℤ)-i-1)*k = u+k := by linear_combination -he
  rw [hc,hp] at hs
  exact hu hs

/-- 每个未配对的层都能独占 M 个原层。只要求边界层有反向连续列，
并不要求求和盒的所有表示唯一。 -/
theorem cutLayer_boundary (S : Finset ℤ) (k : ℤ) (M : ℕ)
    (h : ∀ u ∈ S, u+k ∉ S → ∀ a < M, u-(a:ℤ)*k ∈ S) :
    (S.filter (fun u => u+k ∉ S)).card * M ≤ S.card := by
  let B := S.filter (fun u => u+k ∉ S)
  let f : ℤ × ℕ → ℤ := fun p => p.1 - (p.2:ℤ)*k
  have ha : Set.MapsTo f (↑(B ×ˢ range M)) (↑S) := by
    rintro ⟨u,i⟩ hp
    obtain ⟨hu,hi⟩ := mem_product.mp hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hu
    exact h u hs ht i (mem_range.mp hi)
  have hb : Set.InjOn f (↑(B ×ˢ range M)) := by
    rintro ⟨u,i⟩ hp ⟨v,j⟩ hq he
    obtain ⟨hu,hi⟩ := mem_product.mp hp
    obtain ⟨hv,hj⟩ := mem_product.mp hq
    obtain ⟨hs,ht⟩ := mem_filter.mp hu
    obtain ⟨hr,hw⟩ := mem_filter.mp hv
    change u-(i:ℤ)*k = v-(j:ℤ)*k at he
    have hji := cutLayer_order ht (h v hr hw) (mem_range.mp hj) he
    have hij := cutLayer_order hw (h u hs ht) (mem_range.mp hi) he.symm
    have hij' : i = j := by omega
    subst j
    have huv : u = v := by omega
    rw [huv]
  have hc : (B ×ˢ range M).card ≤ S.card := card_le_card_of_injOn f ha hb
  simpa only [card_product,card_range,B] using hc

/-- 相差一个移动量的两层在同一时刻接合，传递系数只含三幂。
缩放后的偏移仍按较低一层的二进阶计量。 -/
theorem cutLayer_link (y t i k u : ℕ) :
    ∃ p : ℕ, ∃ E : ℤ, (2:ℤ)^(u+t) ∣ E ∧ |E| ≤ 2^(u+t) * 3^k ∧
      (2:ℤ)^(u+k) * cutValue (shortcut^[i+k] y) t =
        3^p * (2^u * cutValue (shortcut^[i] y) t) + E := by
  obtain ⟨p,E,_,hd,hs,he⟩ := cut_switch y t i k
  refine ⟨p,2^u * E,?_,?_,?_⟩
  · rw [pow_add]
    exact mul_dvd_mul_left _ hd
  · rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^u),pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  rw [pow_add,mul_assoc,he,mul_add,mul_left_comm ((2:ℤ)^u)]

end FormalDerivativeCollatz.Coupling
