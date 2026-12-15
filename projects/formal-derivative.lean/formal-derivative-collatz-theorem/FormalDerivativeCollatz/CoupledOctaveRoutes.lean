import FormalDerivativeCollatz.CoupledOctave

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

private theorem hop (hp : OrbitInvariant P) (a b j : ℕ) (ha : a%2 = 1)
    (he : 3*a+1 = 2^j*b) : P a ↔ P b := by
  rw [color_odd hp ha,he,dyadic_color hp]

theorem octave_route_6 (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (6*t+5)) :
    Octave P (6*t+5) ∨ Octave P (32*t+27) := by
  have h1 : P (48*t+41) ↔ P (32*t+27) :=
    (hop hp _ _ 1 (by omega) (by norm_num; omega)).symm
  have h4 : P (256*t+217) ↔ P (18*t+15) := by
    calc
      P (256*t+217) ↔ P (192*t+163) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (288*t+245) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (54*t+46) :=
        hop hp _ _ 4 (by omega) (by norm_num; omega)
      _ ↔ P (18*t+15) :=
        (hop hp _ _ 0 (by omega) (by norm_num; omega)).symm
  have vZero := hw.1
  by_cases vOne : P (48*t+41)
  case neg =>
    left
    exact ⟨vZero,by rwa [show 8*(6*t+5)+1 = 48*t+41 by omega]⟩
  have vTwo := h1.mp vOne
  by_cases vThree : P (256*t+217)
  case neg =>
    right
    exact ⟨vTwo,by rwa [show 8*(32*t+27)+1 = 256*t+217 by omega]⟩
  have vFour := h4.mp vThree
  exact (hw.2 (by rwa [show 3*(6*t+5) = 18*t+15 by omega])).elim

theorem octave_route_16 (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (16*t+9)) :
    Octave P (16*t+9) := by
  have h1 : P (128*t+73) ↔ P (48*t+27) := by
    calc
      P (128*t+73) ↔ P (96*t+55) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (144*t+83) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (216*t+125) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (162*t+94) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (54*t+31) :=
        (hop hp _ _ 0 (by omega) (by norm_num; omega)).symm
      _ ↔ P (72*t+41) :=
        (hop hp _ _ 2 (by omega) (by norm_num; omega)).symm
      _ ↔ P (48*t+27) :=
        (hop hp _ _ 1 (by omega) (by norm_num; omega)).symm
  have vZero := hw.1
  by_cases vOne : P (128*t+73)
  case neg =>
    exact ⟨vZero,by rwa [show 8*(16*t+9)+1 = 128*t+73 by omega]⟩
  have vTwo := h1.mp vOne
  exact (hw.2 (by rwa [show 3*(16*t+9) = 48*t+27 by omega])).elim

theorem octave_route_8 (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (8*t+3)) :
    Octave P (8*t+3) := by
  have h1 : P (64*t+25) ↔ P (24*t+9) := by
    calc
      P (64*t+25) ↔ P (48*t+19) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (72*t+29) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (54*t+22) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (18*t+7) :=
        (hop hp _ _ 0 (by omega) (by norm_num; omega)).symm
      _ ↔ P (24*t+9) :=
        (hop hp _ _ 2 (by omega) (by norm_num; omega)).symm
  have vZero := hw.1
  by_cases vOne : P (64*t+25)
  case neg =>
    exact ⟨vZero,by rwa [show 8*(8*t+3)+1 = 64*t+25 by omega]⟩
  have vTwo := h1.mp vOne
  exact (hw.2 (by rwa [show 3*(8*t+3) = 24*t+9 by omega])).elim

theorem octave_route_144 (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (144*t+81)) :
    Octave P (1024*t+577) := by
  have h0 : P (144*t+81) ↔ P (1024*t+577) := by
    calc
      P (144*t+81) ↔ P (432*t+244) :=
        hop hp _ _ 0 (by omega) (by norm_num; omega)
      _ ↔ P (576*t+325) :=
        (hop hp _ _ 2 (by omega) (by norm_num; omega)).symm
      _ ↔ P (768*t+433) :=
        (hop hp _ _ 2 (by omega) (by norm_num; omega)).symm
      _ ↔ P (1024*t+577) :=
        (hop hp _ _ 2 (by omega) (by norm_num; omega)).symm
  have h11 : P (8192*t+4617) ↔ P (432*t+243) := by
    calc
      P (8192*t+4617) ↔ P (6144*t+3463) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (9216*t+5195) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (13824*t+7793) :=
        hop hp _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (10368*t+5845) :=
        hop hp _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (1944*t+1096) :=
        hop hp _ _ 4 (by omega) (by norm_num; omega)
      _ ↔ P (648*t+365) :=
        (hop hp _ _ 0 (by omega) (by norm_num; omega)).symm
      _ ↔ P (432*t+243) :=
        (hop hp _ _ 1 (by omega) (by norm_num; omega)).symm
  have vZero := hw.1
  have vOne := h0.mp vZero
  by_cases vTwo : P (8192*t+4617)
  case neg =>
    exact ⟨vOne,by rwa [show 8*(1024*t+577)+1 = 8192*t+4617 by omega]⟩
  have vThree := h11.mp vTwo
  exact (hw.2 (by rwa [show 3*(144*t+81) = 432*t+243 by omega])).elim

end FormalDerivativeCollatz.Coupling
