import FormalDerivativeParity.Problems.PolynomialGoldbachLocal

/-!
# 单个模数上的局部因子

固定有限域 `K`（`q = #K`）与首一 `L`（`deg L = e`）。次数 `< e` 的剩余类共 `q ^ e` 个。
本模块证明蓝图 §1 的组合事实：同时避开 `0` 与 `F` 的剩余类个数是

- `q ^ e - 1`，当 `L ∣ F`；
- `q ^ e - 2`，当 `L ∤ F`。

即局部因子 `(s - 1) / s` 与 `(s - 2) / s`（`s = q ^ e`）。这刻画整个线性配对族的
局部可容许类数；局部密度不是素数对下界。
-/

namespace FormalDerivativeParity

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- 次数 `< e` 的剩余类代表集合：从 `Fin e → K` 经 `degreeLTEquiv` 取出。 -/
noncomputable def residues (e : ℕ) : Finset K[X] := by
  classical
  exact (Finset.univ : Finset (Fin e → K)).image
    (fun v => ((Polynomial.degreeLTEquiv K e).symm v : K[X]))

/-- 同时避开 `0` 与 `F` 的剩余类代表。 -/
noncomputable def goodResidues (L F : K[X]) (e : ℕ) : Finset K[X] := by
  classical
  exact (residues (K := K) e).filter (fun a => ¬ L ∣ a ∧ ¬ L ∣ F - a)

/-- 代表集合的成员正是次数低于 `e` 的多项式。 -/
theorem mem_residues {e : ℕ} {a : K[X]} :
    a ∈ residues (K := K) e ↔ a.degree < ((e : ℕ) : WithBot ℕ) := by
  classical
  unfold residues
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
    exact mem_degreeLT.mp ((Polynomial.degreeLTEquiv K e).symm v).2
  · intro h
    refine Finset.mem_image.mpr
      ⟨(Polynomial.degreeLTEquiv K e) ⟨a, mem_degreeLT.mpr h⟩, Finset.mem_univ _, ?_⟩
    show ((Polynomial.degreeLTEquiv K e).symm
      ((Polynomial.degreeLTEquiv K e) ⟨a, mem_degreeLT.mpr h⟩) : K[X]) = a
    rw [LinearEquiv.symm_apply_apply]

/-- 剩余类共 `q ^ e` 个。 -/
theorem card_residues (e : ℕ) :
    (residues (K := K) e).card = Fintype.card K ^ e := by
  classical
  have hinj : Function.Injective
      (fun v : Fin e → K => ((Polynomial.degreeLTEquiv K e).symm v : K[X])) :=
    fun x y hxy => (Polynomial.degreeLTEquiv K e).symm.injective (Subtype.ext hxy)
  rw [residues, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

/-- 次数低于 `e` 且被 `L` 整除的剩余类只有零。 -/
theorem eq_zero_of_dvd_of_degree_lt {L a : K[X]} {e : ℕ}
    (he : L.degree = ((e : ℕ) : WithBot ℕ)) (ha : a.degree < ((e : ℕ) : WithBot ℕ))
    (h : L ∣ a) : a = 0 := by
  refine Polynomial.eq_zero_of_dvd_of_degree_lt h ?_
  rwa [he]

/-- 次数低于 `deg L` 的剩余类由模 `L` 的余数唯一确定。 -/
theorem eq_modByMonic_of_dvd_sub {L F a : K[X]} (hL : L.Monic)
    (ha : a.degree < L.degree) (h : L ∣ F - a) : a = F %ₘ L := by
  have h1 : F %ₘ L = a %ₘ L := Polynomial.modByMonic_eq_of_dvd_sub hL h
  have h2 : a %ₘ L = a := (Polynomial.modByMonic_eq_self_iff hL).mpr ha
  rw [h1, h2]

/-- `L ∣ F` 时，避开 `0` 与 `F` 的剩余类有 `q ^ e - 1` 个。 -/
theorem card_avoiding_residues_of_dvd {L F : K[X]} (hL : L.Monic) {e : ℕ}
    (he : L.natDegree = e) (hFL : L ∣ F) :
    (goodResidues (K := K) L F e).card = Fintype.card K ^ e - 1 := by
  classical
  have hdegL : L.degree = ((e : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hL.ne_zero, he]
  have hbad : (residues (K := K) e).filter
      (fun a => ¬ (¬ L ∣ a ∧ ¬ L ∣ F - a)) = {0} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hne⟩
      have hdega : a.degree < ((e : ℕ) : WithBot ℕ) := mem_residues.mp ha
      rcases not_and_or.mp hne with h | h
      · exact eq_zero_of_dvd_of_degree_lt hdegL hdega (not_not.mp h)
      · have hFa : L ∣ a := by
          have h2 : L ∣ F - (F - a) := dvd_sub hFL (not_not.mp h)
          rwa [sub_sub_cancel] at h2
        exact eq_zero_of_dvd_of_degree_lt hdegL hdega hFa
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [mem_residues]
        simp
      · simp [hFL]
  have h := Finset.card_filter_add_card_filter_not
    (s := residues (K := K) e) (p := fun a => ¬ L ∣ a ∧ ¬ L ∣ F - a)
  unfold goodResidues at h ⊢
  rw [hbad, Finset.card_singleton, card_residues] at h
  omega

/-- `L ∤ F` 时，避开 `0` 与 `F` 的剩余类有 `q ^ e - 2` 个。 -/
theorem card_avoiding_residues_of_not_dvd {L F : K[X]} (hL : L.Monic) {e : ℕ}
    (he : L.natDegree = e) (hFL : ¬ L ∣ F) :
    (goodResidues (K := K) L F e).card = Fintype.card K ^ e - 2 := by
  classical
  have hdegL : L.degree = ((e : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hL.ne_zero, he]
  have hmodne : F %ₘ L ≠ 0 := fun h0 =>
    hFL ((Polynomial.modByMonic_eq_zero_iff_dvd hL).mp h0)
  have hbad : (residues (K := K) e).filter
      (fun a => ¬ (¬ L ∣ a ∧ ¬ L ∣ F - a)) = {0, F %ₘ L} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hne⟩
      have hdega : a.degree < ((e : ℕ) : WithBot ℕ) := mem_residues.mp ha
      have hdegaL : a.degree < L.degree := by rwa [hdegL]
      rcases not_and_or.mp hne with h | h
      · left
        exact eq_zero_of_dvd_of_degree_lt hdegL hdega (not_not.mp h)
      · right
        exact eq_modByMonic_of_dvd_sub hL hdegaL (not_not.mp h)
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [mem_residues]
          simp
        · simp
      · refine ⟨?_, ?_⟩
        · rw [mem_residues]
          rw [← hdegL]
          exact degree_modByMonic_lt F hL
        · have hd : L ∣ F - F %ₘ L := by
            rw [show F - F %ₘ L = -(F %ₘ L - F) by ring]
            exact dvd_neg.mpr (Polynomial.dvd_modByMonic_sub F L)
          simp [hd]
  have h := Finset.card_filter_add_card_filter_not
    (s := residues (K := K) e) (p := fun a => ¬ L ∣ a ∧ ¬ L ∣ F - a)
  unfold goodResidues at h ⊢
  rw [hbad, Finset.card_pair_eq_two_iff.mpr (Ne.symm hmodne), card_residues] at h
  omega

-- 公理审计
#print axioms card_residues
#print axioms eq_modByMonic_of_dvd_sub
#print axioms card_avoiding_residues_of_dvd
#print axioms card_avoiding_residues_of_not_dvd

end FormalDerivativeParity
