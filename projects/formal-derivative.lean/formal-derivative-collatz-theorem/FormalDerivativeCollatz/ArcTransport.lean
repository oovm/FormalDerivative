import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# 同一个周期上错位覆盖的传递

以有限指标集给出各弧的起点和步数。跨零点不切弧，重叠时仍按原长度求和。
-/
namespace FormalDerivativeCollatz
set_option autoImplicit false

variable {r : ℕ} {ι : Type} {a : ZMod r → ℕ} {e : ZMod r}
  {s : ι → ZMod r} {w : ι → ℕ}

def ArcCover (a : ZMod r → ℕ) (e : ZMod r) (s : ι → ZMod r) (w : ι → ℕ) : Prop :=
  ∀ i, a i ≠ a (i+e) → ∃ j, ∃ u : ℕ, u < w j ∧ i = s j + u

/-- 反向平移的错位是原来错位的终点。 -/
theorem ArcCover.reverse (h : ArcCover a e s w) :
    ArcCover a (-e) (fun j => s j + e) w := by
  intro i hi
  obtain ⟨j,u,hu,he⟩ := h (i + -e) (by simpa using Ne.symm hi)
  refine ⟨j,u,hu,?_⟩
  change i = (s j + e) + u
  calc
    i = (i + -e) + e := by abel
    _ = _ := by rw [he]; abel

/-- 多次平移错位必来自沿途某一条实际边。 -/
theorem shift_chain_witness (a : ZMod r → ℕ) (i e : ZMod r) (p : ℕ)
    (h : a i ≠ a (i + p • e)) :
    ∃ n : Fin p, a (i + n.val • e) ≠ a (i + n.val • e + e) := by
  induction p with
  | zero => simp at h
  | succ p ih =>
    rw [succ_nsmul, ← add_assoc] at h
    by_cases he : a i = a (i + p • e)
    · exact ⟨⟨p, Nat.lt_succ_self p⟩, fun hf => h (he.trans hf)⟩
    · obtain ⟨n,hn⟩ := ih he
      exact ⟨n.castSucc,hn⟩

/-- 以 p 组原弧覆盖 p 倍平移，保持每一条弧的原步数。 -/
theorem ArcCover.multiple (h : ArcCover a e s w) (p : ℕ) :
    ArcCover a (p • e) (fun z : Fin p × ι => s z.2 - z.1.val • e)
      (fun z => w z.2) := by
  intro i hi
  obtain ⟨n,hn⟩ := shift_chain_witness a i e p hi
  obtain ⟨j,u,hu,he⟩ := h _ hn
  refine ⟨(n,j),u,hu,?_⟩
  change i = s j - n.val • e + u
  calc
    i = (i + n.val • e) - n.val • e := by abel
    _ = _ := by rw [he]; abel

theorem transported_arc_totals [Fintype ι] (w : ι → ℕ) (p : ℕ) :
    Fintype.card (Fin p × ι) = p * Fintype.card ι ∧
    (∑ z : Fin p × ι, w z.2) = p * ∑ j, w j := by
  simp [Fintype.card_prod, Fintype.sum_prod_type]

end FormalDerivativeCollatz
