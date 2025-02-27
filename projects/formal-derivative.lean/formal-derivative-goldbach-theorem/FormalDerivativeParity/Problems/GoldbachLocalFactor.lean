import FormalDerivativeParity.Problems.PolynomialGoldbachLocal
import FormalDerivativeParity.Problems.DivisibilityCounts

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

section SampleDensity

open scoped BigOperators

/-- 差被 `L` 整除与两端余数相等等价。 -/
theorem dvd_sub_iff_modByMonic_eq {L P A : K[X]} (hL : L.Monic) :
    L ∣ A - P ↔ P %ₘ L = A %ₘ L := by
  constructor
  · intro h
    exact (Polynomial.modByMonic_eq_of_dvd_sub hL h).symm
  · intro h
    have h1 : L ∣ P %ₘ L - P := Polynomial.dvd_modByMonic_sub P L
    have h2 : L ∣ A %ₘ L - A := Polynomial.dvd_modByMonic_sub A L
    have h3 : L ∣ (P %ₘ L - P) - (A %ₘ L - A) := h1.sub h2
    have h4 : (P %ₘ L - P) - (A %ₘ L - A) = A - P := by rw [h]; ring
    rwa [h4] at h3

/-- 两端都不被 `L` 整除等价于余数既非零也非目标的余数。 -/
theorem good_iff_residues {L A : K[X]} (hL : L.Monic) (P : K[X]) :
    (¬ L ∣ P ∧ ¬ L ∣ A - P) ↔ (P %ₘ L ≠ 0 ∧ P %ₘ L ≠ A %ₘ L) := by
  rw [ne_eq, ne_eq, ← Polynomial.modByMonic_eq_zero_iff_dvd hL,
    ← dvd_sub_iff_modByMonic_eq (A := A) (P := P) hL]

/-- 次数低于 `e` 的余数落在 `goodResidues` 中的判据。 -/
theorem mem_goodResidues_iff {L A : K[X]} (hL : L.Monic) {e : ℕ}
    (he : L.natDegree = e) {a : K[X]} (ha : a.degree < ((e : ℕ) : WithBot ℕ)) :
    a ∈ goodResidues (K := K) L A e ↔ a ≠ 0 ∧ a ≠ A %ₘ L := by
  classical
  have haL : a.degree < L.degree := by rwa [degree_eq_natDegree hL.ne_zero, he]
  have hself : a %ₘ L = a := (Polynomial.modByMonic_eq_self_iff hL).mpr haL
  have hiff : L ∣ A - a ↔ a = A %ₘ L := by
    rw [dvd_sub_iff_modByMonic_eq (A := A) (P := a) hL, hself]
  unfold goodResidues
  rw [Finset.mem_filter, mem_residues]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h0
      exact h1 (h0 ▸ dvd_zero L)
    · intro h
      exact h2 (hiff.mpr h)
  · rintro ⟨h1, h2⟩
    refine ⟨ha, ?_, ?_⟩
    · intro hd
      apply h1
      have h0 : a %ₘ L = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr hd
      rwa [hself] at h0
    · intro hd
      exact h2 (hiff.mp hd)

/-- 每个余数类里的样本数都是 `q ^ (m - e)`。 -/
theorem card_residue_fiber (L : K[X]) (hL : L.Monic) {e m : ℕ}
    (he : L.natDegree = e) (a : K[X]) (ha : a.degree < ((e : ℕ) : WithBot ℕ))
    (hem : e ≤ m) :
    Nat.card { P : MonicDeg (F := K) m // P.1 %ₘ L = a }
      = Fintype.card K ^ (m - e) := by
  classical
  have key : ∀ Q : MonicDeg (F := K) m, Q.1 %ₘ L = a → L ∣ Q.1 - a := by
    intro Q hQ
    rw [← hQ]
    rw [show Q.1 - Q.1 %ₘ L = -(Q.1 %ₘ L - Q.1) by ring]
    exact dvd_neg.mpr (Polynomial.dvd_modByMonic_sub Q.1 L)
  have hself : a %ₘ L = a :=
    (Polynomial.modByMonic_eq_self_iff hL).mpr (by
      rwa [degree_eq_natDegree hL.ne_zero, he])
  have hequiv : { P : MonicDeg (F := K) m // P.1 %ₘ L = a } ≃
      { P : MonicDeg (F := K) m // L ∣ P.1 - a } :=
    { toFun := fun P => ⟨P.1, key P.1 P.2⟩
      invFun := fun P => ⟨P.1, by
        have h1 : P.1.1 %ₘ L = a %ₘ L := Polynomial.modByMonic_eq_of_dvd_sub hL P.2
        rw [h1, hself]⟩
      left_inv := fun P => by apply Subtype.ext; rfl
      right_inv := fun P => by apply Subtype.ext; rfl }
  rw [Nat.card_congr hequiv]
  exact card_dvd_sub L a hL he ha hem

/-- 单模数的样本局部密度：好样本数等于余数个数乘每个余数类的样本数。 -/
theorem card_good_samples {L A : K[X]} (hL : L.Monic) {e m : ℕ}
    (he : L.natDegree = e) (hem : e ≤ m) :
    Nat.card { P : MonicDeg (F := K) m // ¬ L ∣ P.1 ∧ ¬ L ∣ A - P.1 }
      = (goodResidues (K := K) L A e).card * Fintype.card K ^ (m - e) := by
  classical
  set s : Finset (MonicDeg (F := K) m) :=
    Finset.univ.filter (fun P => ¬ L ∣ P.1 ∧ ¬ L ∣ A - P.1) with hs
  have hcard : Nat.card { P : MonicDeg (F := K) m // ¬ L ∣ P.1 ∧ ¬ L ∣ A - P.1 }
      = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdeg : ∀ a ∈ goodResidues (K := K) L A e,
      a.degree < ((e : ℕ) : WithBot ℕ) := by
    intro a ha
    unfold goodResidues at ha
    exact mem_residues.mp (Finset.mem_filter.mp ha).1
  have hmem : ∀ P ∈ s, P.1 %ₘ L ∈ goodResidues (K := K) L A e := by
    intro P hP
    rw [hs, Finset.mem_filter] at hP
    obtain ⟨h1, h2⟩ := hP.2
    have hlt : (P.1 %ₘ L).degree < L.degree := degree_modByMonic_lt P.1 hL
    have hlt' : (P.1 %ₘ L).degree < ((e : ℕ) : WithBot ℕ) := by
      rwa [degree_eq_natDegree hL.ne_zero, he] at hlt
    rw [mem_goodResidues_iff (A := A) hL he hlt']
    constructor
    · rw [ne_eq, Polynomial.modByMonic_eq_zero_iff_dvd hL]
      exact h1
    · rw [ne_eq, ← dvd_sub_iff_modByMonic_eq (A := A) (P := P.1) hL]
      exact h2
  have hfiber : ∀ a ∈ goodResidues (K := K) L A e,
      (s.filter (fun P => P.1 %ₘ L = a)).card = Fintype.card K ^ (m - e) := by
    intro a ha
    have hset : (s.filter (fun P => P.1 %ₘ L = a))
        = (Finset.univ.filter (fun P : MonicDeg (F := K) m => P.1 %ₘ L = a)) := by
      rw [hs, Finset.filter_filter]
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, hres⟩
        exact hres
      · intro hres
        refine ⟨?_, hres⟩
        have ha' := (mem_goodResidues_iff (A := A) hL he (hdeg a ha)).mp ha
        rw [good_iff_residues hL P.1, hres]
        exact ha'
    rw [hset, ← Fintype.card_subtype (fun P : MonicDeg (F := K) m => P.1 %ₘ L = a),
      ← Nat.card_eq_fintype_card]
    exact card_residue_fiber L hL he a (hdeg a ha) hem
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun P : MonicDeg (F := K) m => P.1 %ₘ L)
    (s := s) (t := goodResidues (K := K) L A e) hmem
  rw [hcard]
  calc s.card = ∑ a ∈ goodResidues (K := K) L A e,
        (s.filter (fun P => P.1 %ₘ L = a)).card := hsum
    _ = ∑ a ∈ goodResidues (K := K) L A e, Fintype.card K ^ (m - e) :=
        Finset.sum_congr rfl hfiber
    _ = (goodResidues (K := K) L A e).card * Fintype.card K ^ (m - e) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- `L ∣ A` 时的样本局部密度：`(q^e - 1)·q^(m-e)`。 -/
theorem card_good_samples_of_dvd {L A : K[X]} (hL : L.Monic) {e m : ℕ}
    (he : L.natDegree = e) (hem : e ≤ m) (hLA : L ∣ A) :
    Nat.card { P : MonicDeg (F := K) m // ¬ L ∣ P.1 ∧ ¬ L ∣ A - P.1 }
      = (Fintype.card K ^ e - 1) * Fintype.card K ^ (m - e) := by
  rw [card_good_samples hL he hem, card_avoiding_residues_of_dvd hL he hLA]

/-- `L ∤ A` 时的样本局部密度：`(q^e - 2)·q^(m-e)`。 -/
theorem card_good_samples_of_not_dvd {L A : K[X]} (hL : L.Monic) {e m : ℕ}
    (he : L.natDegree = e) (hem : e ≤ m) (hLA : ¬ L ∣ A) :
    Nat.card { P : MonicDeg (F := K) m // ¬ L ∣ P.1 ∧ ¬ L ∣ A - P.1 }
      = (Fintype.card K ^ e - 2) * Fintype.card K ^ (m - e) := by
  rw [card_good_samples hL he hem, card_avoiding_residues_of_not_dvd hL he hLA]

end SampleDensity

-- 公理审计
#print axioms card_residues
#print axioms eq_modByMonic_of_dvd_sub
#print axioms card_avoiding_residues_of_dvd
#print axioms card_avoiding_residues_of_not_dvd
#print axioms card_residue_fiber
#print axioms card_good_samples
#print axioms card_good_samples_of_dvd
#print axioms card_good_samples_of_not_dvd

end FormalDerivativeParity
