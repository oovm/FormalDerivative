import FormalDerivativeParity.Problems.CubeTargetRepresentation

/-!
# 筛法局部因子：单模数坏类计数

`CubeTargetRepresentation` 把 `F = H³` 的表示化归为 `A ∈ degreeLT h` 上的两条不可约条件。
本模块给出筛法所需的单模数上界：

* `natDegree_divByMonic_lt`：`A, A₀ ∈ degreeLT h`、`L` 首一且 `deg L = e ≤ h`、`L ∣ A - A₀` 时，
  商 `(A - A₀) /ₘ L` 的次数小于 `h - e`；
* `card_bad_cube_le`：模不可约 `L`，`L ∣ A³ - c` 的解在 `deg A < h` 的样本里至多 `3^(h-e)` 个。

证明：立方根唯一（`dvd_sub_of_cube_sub_dvd`）把解集放进一个陪集；取任一解 `A₀`，
`A ↦ (A - A₀) /ₘ L` 是解集到 `degreeLT (h-e)` 的单射。这是“每个模数至多一个坏剩余类”
的局部因子；它不提供 `A` 上的不可约性计数。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 陪集商的次数界：`A, A₀ ∈ degreeLT h`、`deg L = e ≤ h`、`L ∣ A - A₀` 时，
`(A - A₀) /ₘ L` 的次数小于 `h - e`。 -/
theorem natDegree_divByMonic_lt {L A A₀ : (ZMod 3)[X]} (hL : L.Monic) {e h : ℕ}
    (he : L.natDegree = e) (heh : e ≤ h)
    (hA : A.degree < ((h : ℕ) : WithBot ℕ)) (hA₀ : A₀.degree < ((h : ℕ) : WithBot ℕ))
    (hdvd : L ∣ A - A₀) :
    ((A - A₀) /ₘ L).degree < ((h - e : ℕ) : WithBot ℕ) := by
  classical
  have hLne : L ≠ 0 := hL.ne_zero
  have hmod : (A - A₀) %ₘ L = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr hdvd
  have hdecomp : L * ((A - A₀) /ₘ L) = A - A₀ := by
    have h' := (A - A₀).modByMonic_add_div L
    rw [hmod, zero_add] at h'
    exact h'
  have hdeg : (A - A₀).degree < ((h : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hA hA₀)
  rcases eq_or_ne ((A - A₀) /ₘ L) 0 with h0 | h0
  · rw [h0]
    simp
  · have hLQ : (L * ((A - A₀) /ₘ L)).degree < ((h : ℕ) : WithBot ℕ) := by
      rw [hdecomp]
      exact hdeg
    rw [degree_mul, degree_eq_natDegree hLne, degree_eq_natDegree h0, he] at hLQ
    have hsum : e + ((A - A₀) /ₘ L).natDegree < h := by
      exact_mod_cast hLQ
    rw [degree_eq_natDegree h0]
    exact_mod_cast (by omega : ((A - A₀) /ₘ L).natDegree < h - e)

/-- 模不可约 `L`（`deg L = e ≤ h`），`L ∣ A³ - c` 的解在 `deg A < h` 的样本里至多 `3^(h-e)` 个。 -/
theorem card_bad_cube_le {L c : (ZMod 3)[X]} (hL : L.Monic) (hLirr : Irreducible L)
    {e h : ℕ} (he : L.natDegree = e) (heh : e ≤ h) :
    Nat.card {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c}
      ≤ 3 ^ (h - e) := by
  classical
  have hcard : Nat.card (Polynomial.degreeLT (ZMod 3) (h - e)) = 3 ^ (h - e) := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) (h - e)).toEquiv]
    simp
  by_cases hne : ∃ A : Polynomial.degreeLT (ZMod 3) h, L ∣ (A : (ZMod 3)[X]) ^ 3 - c
  · obtain ⟨A₀, hA₀⟩ := hne
    let f : {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c} →
        Polynomial.degreeLT (ZMod 3) (h - e) :=
      fun A => ⟨((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L,
        mem_degreeLT.mpr (natDegree_divByMonic_lt hL he heh (mem_degreeLT.mp A.1.2)
          (mem_degreeLT.mp A₀.2) (dvd_sub_of_cube_sub_dvd hLirr A.2 hA₀))⟩
    have hinj : Function.Injective f := by
      intro A B hAB
      have hQ : ((A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L =
          ((B.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L :=
        congrArg Subtype.val hAB
      have hdecomp : ∀ X : Polynomial.degreeLT (ZMod 3) h, L ∣ (X : (ZMod 3)[X]) ^ 3 - c →
          L * (((X : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) /ₘ L) =
            (X : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
        intro X hX
        have hdvd : L ∣ (X : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) :=
          dvd_sub_of_cube_sub_dvd hLirr hX hA₀
        have hmod : ((X : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])) %ₘ L = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr hdvd
        have h' := ((X : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X])).modByMonic_add_div L
        rw [hmod, zero_add] at h'
        exact h'
      have hEq : (A.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) =
          (B.1 : (ZMod 3)[X]) - (A₀ : (ZMod 3)[X]) := by
        rw [← hdecomp A.1 A.2, ← hdecomp B.1 B.2, hQ]
      apply Subtype.ext
      apply Subtype.ext
      have h' := congrArg (fun z : (ZMod 3)[X] => z + (A₀ : (ZMod 3)[X])) hEq
      rwa [sub_add_cancel, sub_add_cancel] at h'
    calc Nat.card {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c}
        ≤ Nat.card (Polynomial.degreeLT (ZMod 3) (h - e)) :=
          Nat.card_le_card_of_injective f hinj
      _ = 3 ^ (h - e) := hcard
  · haveI : IsEmpty {A : Polynomial.degreeLT (ZMod 3) h // L ∣ (A : (ZMod 3)[X]) ^ 3 - c} :=
      ⟨fun A => hne ⟨A.1, A.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

-- 公理审计
#print axioms natDegree_divByMonic_lt
#print axioms card_bad_cube_le

end FormalDerivativeParity
