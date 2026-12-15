import FormalDerivativeCollatz.CoupledBands

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

private theorem double_step (hp : OrbitInvariant P) {x y : ℕ} (he : y = 2*x) :
    P x ↔ P y := by rw [he,color_double hp]

private theorem odd_step (hp : OrbitInvariant P) {x y : ℕ} (ho : x%2 = 1)
    (he : y = 3*x+1) : P x ↔ P y := by rw [he,color_odd hp ho]

theorem outward_four_one (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (4*t+1)) :
    Outward P (64*t+21) ∨
    Outward P (192*t+63) ∨
    Outward P (96*t+31) ∨
    Outward P (72*t+23) ∨
    Outward P (24*t+7) := by
  by_contra hf
  push Not at hf
  have pass (x : ℕ) (h : ¬ Outward P x) (ha : P x) : P (3*x) := by
    by_contra hb
    exact h ⟨ha,hb⟩
  have start := hw.1
  apply hw.2
  rw [show 3*(4*t+1) = 12*t+3 by omega]
  have h1 : P (12*t+4) := (odd_step hp (x := 4*t+1) (y := 12*t+4) (by omega) (by omega)).mp start
  have h2 : P (24*t+8) := (double_step hp (x := 12*t+4) (y := 24*t+8) (by omega)).mp h1
  have h3 : P (48*t+16) := (double_step hp (x := 24*t+8) (y := 48*t+16) (by omega)).mp h2
  have h4 : P (96*t+32) := (double_step hp (x := 48*t+16) (y := 96*t+32) (by omega)).mp h3
  have h5 : P (192*t+64) := (double_step hp (x := 96*t+32) (y := 192*t+64) (by omega)).mp h4
  have h6 : P (64*t+21) := (odd_step hp (x := 64*t+21) (y := 192*t+64) (by omega) (by omega)).mpr h5
  have h7 : P (192*t+63) := by
      rw [show 192*t+63 = 3*(64*t+21) by omega]
      exact pass _ hf.1 h6
  have h8 : P (576*t+189) := by
      rw [show 576*t+189 = 3*(192*t+63) by omega]
      exact pass _ hf.2.1 h7
  have h9 : P (1728*t+568) := (odd_step hp (x := 576*t+189) (y := 1728*t+568) (by omega) (by omega)).mp h8
  have h10 : P (864*t+284) := (double_step hp (x := 864*t+284) (y := 1728*t+568) (by omega)).mpr h9
  have h11 : P (432*t+142) := (double_step hp (x := 432*t+142) (y := 864*t+284) (by omega)).mpr h10
  have h12 : P (144*t+47) := (odd_step hp (x := 144*t+47) (y := 432*t+142) (by omega) (by omega)).mpr h11
  have h13 : P (288*t+94) := (double_step hp (x := 144*t+47) (y := 288*t+94) (by omega)).mp h12
  have h14 : P (96*t+31) := (odd_step hp (x := 96*t+31) (y := 288*t+94) (by omega) (by omega)).mpr h13
  have h15 : P (288*t+93) := by
      rw [show 288*t+93 = 3*(96*t+31) by omega]
      exact pass _ hf.2.2.1 h14
  have h16 : P (864*t+280) := (odd_step hp (x := 288*t+93) (y := 864*t+280) (by omega) (by omega)).mp h15
  have h17 : P (432*t+140) := (double_step hp (x := 432*t+140) (y := 864*t+280) (by omega)).mpr h16
  have h18 : P (216*t+70) := (double_step hp (x := 216*t+70) (y := 432*t+140) (by omega)).mpr h17
  have h19 : P (72*t+23) := (odd_step hp (x := 72*t+23) (y := 216*t+70) (by omega) (by omega)).mpr h18
  have h20 : P (216*t+69) := by
      rw [show 216*t+69 = 3*(72*t+23) by omega]
      exact pass _ hf.2.2.2.1 h19
  have h21 : P (648*t+208) := (odd_step hp (x := 216*t+69) (y := 648*t+208) (by omega) (by omega)).mp h20
  have h22 : P (324*t+104) := (double_step hp (x := 324*t+104) (y := 648*t+208) (by omega)).mpr h21
  have h23 : P (162*t+52) := (double_step hp (x := 162*t+52) (y := 324*t+104) (by omega)).mpr h22
  have h24 : P (54*t+17) := (odd_step hp (x := 54*t+17) (y := 162*t+52) (by omega) (by omega)).mpr h23
  have h25 : P (108*t+34) := (double_step hp (x := 54*t+17) (y := 108*t+34) (by omega)).mp h24
  have h26 : P (36*t+11) := (odd_step hp (x := 36*t+11) (y := 108*t+34) (by omega) (by omega)).mpr h25
  have h27 : P (72*t+22) := (double_step hp (x := 36*t+11) (y := 72*t+22) (by omega)).mp h26
  have h28 : P (24*t+7) := (odd_step hp (x := 24*t+7) (y := 72*t+22) (by omega) (by omega)).mpr h27
  have h29 : P (72*t+21) := by
      rw [show 72*t+21 = 3*(24*t+7) by omega]
      exact pass _ hf.2.2.2.2 h28
  have h30 : P (216*t+64) := (odd_step hp (x := 72*t+21) (y := 216*t+64) (by omega) (by omega)).mp h29
  have h31 : P (108*t+32) := (double_step hp (x := 108*t+32) (y := 216*t+64) (by omega)).mpr h30
  have h32 : P (54*t+16) := (double_step hp (x := 54*t+16) (y := 108*t+32) (by omega)).mpr h31
  have h33 : P (18*t+5) := (odd_step hp (x := 18*t+5) (y := 54*t+16) (by omega) (by omega)).mpr h32
  have h34 : P (36*t+10) := (double_step hp (x := 18*t+5) (y := 36*t+10) (by omega)).mp h33
  have h35 : P (12*t+3) := (odd_step hp (x := 12*t+3) (y := 36*t+10) (by omega) (by omega)).mpr h34
  exact h35

theorem outward_six_three (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (6*t+3)) :
    Outward P (32*t+17) ∨
    Outward P (64*t+33) := by
  by_contra hf
  push Not at hf
  have pass (x : ℕ) (h : ¬ Outward P x) (ha : P x) : P (3*x) := by
    by_contra hb
    exact h ⟨ha,hb⟩
  have start := hw.1
  apply hw.2
  rw [show 3*(6*t+3) = 18*t+9 by omega]
  have h1 : P (18*t+10) := (odd_step hp (x := 6*t+3) (y := 18*t+10) (by omega) (by omega)).mp start
  have h2 : P (36*t+20) := (double_step hp (x := 18*t+10) (y := 36*t+20) (by omega)).mp h1
  have h3 : P (72*t+40) := (double_step hp (x := 36*t+20) (y := 72*t+40) (by omega)).mp h2
  have h4 : P (24*t+13) := (odd_step hp (x := 24*t+13) (y := 72*t+40) (by omega) (by omega)).mpr h3
  have h5 : P (48*t+26) := (double_step hp (x := 24*t+13) (y := 48*t+26) (by omega)).mp h4
  have h6 : P (96*t+52) := (double_step hp (x := 48*t+26) (y := 96*t+52) (by omega)).mp h5
  have h7 : P (32*t+17) := (odd_step hp (x := 32*t+17) (y := 96*t+52) (by omega) (by omega)).mpr h6
  have h8 : P (96*t+51) := by
      rw [show 96*t+51 = 3*(32*t+17) by omega]
      exact pass _ hf.1 h7
  have h9 : P (288*t+154) := (odd_step hp (x := 96*t+51) (y := 288*t+154) (by omega) (by omega)).mp h8
  have h10 : P (144*t+77) := (double_step hp (x := 144*t+77) (y := 288*t+154) (by omega)).mpr h9
  have h11 : P (432*t+232) := (odd_step hp (x := 144*t+77) (y := 432*t+232) (by omega) (by omega)).mp h10
  have h12 : P (216*t+116) := (double_step hp (x := 216*t+116) (y := 432*t+232) (by omega)).mpr h11
  have h13 : P (108*t+58) := (double_step hp (x := 108*t+58) (y := 216*t+116) (by omega)).mpr h12
  have h14 : P (36*t+19) := (odd_step hp (x := 36*t+19) (y := 108*t+58) (by omega) (by omega)).mpr h13
  have h15 : P (72*t+38) := (double_step hp (x := 36*t+19) (y := 72*t+38) (by omega)).mp h14
  have h16 : P (144*t+76) := (double_step hp (x := 72*t+38) (y := 144*t+76) (by omega)).mp h15
  have h17 : P (48*t+25) := (odd_step hp (x := 48*t+25) (y := 144*t+76) (by omega) (by omega)).mpr h16
  have h18 : P (96*t+50) := (double_step hp (x := 48*t+25) (y := 96*t+50) (by omega)).mp h17
  have h19 : P (192*t+100) := (double_step hp (x := 96*t+50) (y := 192*t+100) (by omega)).mp h18
  have h20 : P (64*t+33) := (odd_step hp (x := 64*t+33) (y := 192*t+100) (by omega) (by omega)).mpr h19
  have h21 : P (192*t+99) := by
      rw [show 192*t+99 = 3*(64*t+33) by omega]
      exact pass _ hf.2 h20
  have h22 : P (576*t+298) := (odd_step hp (x := 192*t+99) (y := 576*t+298) (by omega) (by omega)).mp h21
  have h23 : P (288*t+149) := (double_step hp (x := 288*t+149) (y := 576*t+298) (by omega)).mpr h22
  have h24 : P (864*t+448) := (odd_step hp (x := 288*t+149) (y := 864*t+448) (by omega) (by omega)).mp h23
  have h25 : P (432*t+224) := (double_step hp (x := 432*t+224) (y := 864*t+448) (by omega)).mpr h24
  have h26 : P (216*t+112) := (double_step hp (x := 216*t+112) (y := 432*t+224) (by omega)).mpr h25
  have h27 : P (108*t+56) := (double_step hp (x := 108*t+56) (y := 216*t+112) (by omega)).mpr h26
  have h28 : P (54*t+28) := (double_step hp (x := 54*t+28) (y := 108*t+56) (by omega)).mpr h27
  have h29 : P (18*t+9) := (odd_step hp (x := 18*t+9) (y := 54*t+28) (by omega) (by omega)).mpr h28
  exact h29

theorem outward_twentyfour_last (hp : OrbitInvariant P) (t : ℕ)
    (hw : Outward P (24*t+23)) :
    Outward P (384*t+373) ∨
    Outward P (1152*t+1119) ∨
    Outward P (864*t+839) ∨
    Outward P (128*t+123) := by
  by_contra hf
  push Not at hf
  have pass (x : ℕ) (h : ¬ Outward P x) (ha : P x) : P (3*x) := by
    by_contra hb
    exact h ⟨ha,hb⟩
  have start := hw.1
  apply hw.2
  rw [show 3*(24*t+23) = 72*t+69 by omega]
  have h1 : P (72*t+70) := (odd_step hp (x := 24*t+23) (y := 72*t+70) (by omega) (by omega)).mp start
  have h2 : P (144*t+140) := (double_step hp (x := 72*t+70) (y := 144*t+140) (by omega)).mp h1
  have h3 : P (288*t+280) := (double_step hp (x := 144*t+140) (y := 288*t+280) (by omega)).mp h2
  have h4 : P (576*t+560) := (double_step hp (x := 288*t+280) (y := 576*t+560) (by omega)).mp h3
  have h5 : P (1152*t+1120) := (double_step hp (x := 576*t+560) (y := 1152*t+1120) (by omega)).mp h4
  have h6 : P (384*t+373) := (odd_step hp (x := 384*t+373) (y := 1152*t+1120) (by omega) (by omega)).mpr h5
  have h7 : P (1152*t+1119) := by
      rw [show 1152*t+1119 = 3*(384*t+373) by omega]
      exact pass _ hf.1 h6
  have h8 : P (3456*t+3357) := by
      rw [show 3456*t+3357 = 3*(1152*t+1119) by omega]
      exact pass _ hf.2.1 h7
  have h9 : P (10368*t+10072) := (odd_step hp (x := 3456*t+3357) (y := 10368*t+10072) (by omega) (by omega)).mp h8
  have h10 : P (5184*t+5036) := (double_step hp (x := 5184*t+5036) (y := 10368*t+10072) (by omega)).mpr h9
  have h11 : P (2592*t+2518) := (double_step hp (x := 2592*t+2518) (y := 5184*t+5036) (by omega)).mpr h10
  have h12 : P (864*t+839) := (odd_step hp (x := 864*t+839) (y := 2592*t+2518) (by omega) (by omega)).mpr h11
  have h13 : P (2592*t+2517) := by
      rw [show 2592*t+2517 = 3*(864*t+839) by omega]
      exact pass _ hf.2.2.1 h12
  have h14 : P (7776*t+7552) := (odd_step hp (x := 2592*t+2517) (y := 7776*t+7552) (by omega) (by omega)).mp h13
  have h15 : P (3888*t+3776) := (double_step hp (x := 3888*t+3776) (y := 7776*t+7552) (by omega)).mpr h14
  have h16 : P (1944*t+1888) := (double_step hp (x := 1944*t+1888) (y := 3888*t+3776) (by omega)).mpr h15
  have h17 : P (972*t+944) := (double_step hp (x := 972*t+944) (y := 1944*t+1888) (by omega)).mpr h16
  have h18 : P (486*t+472) := (double_step hp (x := 486*t+472) (y := 972*t+944) (by omega)).mpr h17
  have h19 : P (162*t+157) := (odd_step hp (x := 162*t+157) (y := 486*t+472) (by omega) (by omega)).mpr h18
  have h20 : P (324*t+314) := (double_step hp (x := 162*t+157) (y := 324*t+314) (by omega)).mp h19
  have h21 : P (648*t+628) := (double_step hp (x := 324*t+314) (y := 648*t+628) (by omega)).mp h20
  have h22 : P (216*t+209) := (odd_step hp (x := 216*t+209) (y := 648*t+628) (by omega) (by omega)).mpr h21
  have h23 : P (432*t+418) := (double_step hp (x := 216*t+209) (y := 432*t+418) (by omega)).mp h22
  have h24 : P (144*t+139) := (odd_step hp (x := 144*t+139) (y := 432*t+418) (by omega) (by omega)).mpr h23
  have h25 : P (288*t+278) := (double_step hp (x := 144*t+139) (y := 288*t+278) (by omega)).mp h24
  have h26 : P (576*t+556) := (double_step hp (x := 288*t+278) (y := 576*t+556) (by omega)).mp h25
  have h27 : P (192*t+185) := (odd_step hp (x := 192*t+185) (y := 576*t+556) (by omega) (by omega)).mpr h26
  have h28 : P (384*t+370) := (double_step hp (x := 192*t+185) (y := 384*t+370) (by omega)).mp h27
  have h29 : P (128*t+123) := (odd_step hp (x := 128*t+123) (y := 384*t+370) (by omega) (by omega)).mpr h28
  have h30 : P (384*t+369) := by
      rw [show 384*t+369 = 3*(128*t+123) by omega]
      exact pass _ hf.2.2.2 h29
  have h31 : P (1152*t+1108) := (odd_step hp (x := 384*t+369) (y := 1152*t+1108) (by omega) (by omega)).mp h30
  have h32 : P (576*t+554) := (double_step hp (x := 576*t+554) (y := 1152*t+1108) (by omega)).mpr h31
  have h33 : P (288*t+277) := (double_step hp (x := 288*t+277) (y := 576*t+554) (by omega)).mpr h32
  have h34 : P (864*t+832) := (odd_step hp (x := 288*t+277) (y := 864*t+832) (by omega) (by omega)).mp h33
  have h35 : P (432*t+416) := (double_step hp (x := 432*t+416) (y := 864*t+832) (by omega)).mpr h34
  have h36 : P (216*t+208) := (double_step hp (x := 216*t+208) (y := 432*t+416) (by omega)).mpr h35
  have h37 : P (72*t+69) := (odd_step hp (x := 72*t+69) (y := 216*t+208) (by omega) (by omega)).mpr h36
  exact h37

end FormalDerivativeCollatz.Coupling
