import FormalDerivativeRiemann.KummerMonoSeparationGen

set_option maxHeartbeats 5000000
set_option autoImplicit false

/-!
# 非零系数中的唯一最高权重与一般 `W≠0`（逻辑块 S77）

给定两两不同的单项式参数 `(j_i,a_i)`，由 S76 其权重两两不同。
在 `S={i∈s | c_i≠0}` 中取权重最大的 `i₀`。若 `c` 不全为零，则 `S` 非空，
且其他非零项的权重严格小于 `i₀`。结合 `t<e`，S72 给出

`WofMColumn ... ≠ 0`。

这正是参数碰撞 `b≠b'` 后取 `c_i=b_i-b'_i` 所需的非零性出口。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- **唯一最高权重项存在**。 -/
theorem exists_max_weight_index {m d : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    {D : F[X]} {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (j : ι → Fin m) (a : ι → ℕ)
    (hinj : Set.InjOn (fun i => ((j i).val, a i)) s)
    (hcne : ∃ i ∈ s, c i ≠ 0) :
    ∃ i₀ ∈ s, c i₀ ≠ 0 ∧ ∀ i ∈ s, i ≠ i₀ → c i ≠ 0 →
      kummerWeight (F := F) d m (j i).val (X ^ a i)
        < kummerWeight (F := F) d m (j i₀).val (X ^ a i₀) := by
  classical
  let S : Finset ι := s.filter (fun i => c i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hcne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S
    (fun i => kummerWeight (F := F) d m (j i).val (X ^ a i)) hSne
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀S).1
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  refine ⟨i₀, hi₀s, hci₀, ?_⟩
  intro i his hii hci
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨his, hci⟩
  have hle := hmax i hiS
  have hne : kummerWeight (F := F) d m (j i).val (X ^ a i)
      ≠ kummerWeight (F := F) d m (j i₀).val (X ^ a i₀) := by
    apply kummerWeight_X_pow_ne_of_pair_ne hm hco
    intro hpair
    have hpair' : ((j i).val, a i) = ((j i₀).val, a i₀) := by
      exact congrArg (fun p : Fin m × ℕ => (p.1.val, p.2)) hpair
    have hii' : i = i₀ := hinj his hi₀s hpair'
    exact hii hii'
  omega

/-- **一般 `W≠0`**（最高权重在非零系数项中选取）。 -/
theorem exists_WofMColumn_ne_zero_of_pair_inj
    {m d e q t : ℕ} (hm : 0 < m) (hco : Nat.Coprime m d)
    (he : e = m * q + 1) (ht : t < e)
    {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (j : ι → Fin m) (a : ι → ℕ)
    (hinj : Set.InjOn (fun i => ((j i).val, a i)) s)
    (hc : ∀ i ∈ s, ∀ k : Fin m, kummerWeight d m k.val ((c i).A k) ≤ t)
    (hcne : ∃ i ∈ s, c i ≠ 0) :
    ∃ r : Fin m, WofMColumn D e q s c j a r ≠ 0 := by
  obtain ⟨i₀, hi₀s, hci₀, hmono⟩ :=
    exists_max_weight_index hm hco s c j a hinj hcne
  have hex : ∃ k : Fin m, (c i₀).A k ≠ 0 := by
    by_contra h
    push Not at h
    apply hci₀
    apply CFuncM.ext
    intro k
    exact h k
  obtain ⟨k₀, hk₀⟩ := hex
  exact WofMColumn_ne_zero_of_max_strictMono hm he ht hD0 hD
    s i₀ hi₀s c j a hc hmono k₀ hk₀

end Kummer
end FormalDerivativeRiemann
