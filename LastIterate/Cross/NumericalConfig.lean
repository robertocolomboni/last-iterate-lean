module
public import LastIterate.Cross.Calibration
public import LastIterate.Cross.StageDates
public import LastIterate.Forecast.MidpointMoments

/-! Numerical configuration consumed by the actual normalized cross PAC
result. The inputs are those of the proof, not energy or probability
certificates furnished by the learner. -/
@[expose] public section
namespace LastIterate.Cross
open Real

structure NumericalConfig (n d Q : ℕ) (c C γ A L δ : ℝ) where
  r : ℕ
  h : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  level : 1≤L
  gap : 0<h
  variation : 0≤v
  order : 2≤u
  z_le : z≤L
  z_min : 10^12*(1+sqrt d)≤z
  tall : 10^15*(1+A^2)≤L
  cut : 1600000000000000*(1+log (cutoff n Q (r+1) L)+2*u+A^2)≤L
  height : (6*d:ℕ)*h≤L
  rows : C*((d:ℝ)+(6*d:ℕ)+2)≤(r+1:ℕ)
  cost : ∀ s≤n-cutoff n Q (r+1) L,cutoff n Q (r+1) L<n →
    exp 1*(1000000000000*forecastCost (n-s) (stageT n Q (r+1) L s) u z)≤v
  size : 8*(4*(exp 1*4380000)*sqrt u)^2≤h
  angle : 2/L+16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(4*sqrt d)
  motion : 1≤4*(exp 1*4380000)*sqrt u
  sep : 2+h/8≤L/2
  variation_gap : 2+v+h/8≤h/2
  cap : C*(v+u)/γ≤h/8
  prior : 2+h/8+v+C*u≤h
  errors : let m := 6*d
    let ε := (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c*(r+1:ℕ)))+exp (-u)+exp (-u)
    exp (-u)+(exp (-L/10^12)+m*(4*exp (-(z^2/10^13))))+m*ε ≤ δ
  /-- Keep the actual separate allocations, not merely their aggregate.
  These are proved by the same scalar calibration as `errors`. -/
  split_errors : let m := 6*d
    let ε := (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c*(r+1:ℕ)))+exp (-u)+exp (-u)
    exp (-u)≤δ/4 ∧ exp (-L/10^12)+m*(4*exp (-(z^2/10^13)))≤δ/4 ∧
      ε≤δ/(10*m)
  /-- The local angular budget before adding the terminal distance term. -/
  local_angle : 16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(8*sqrt d)

end LastIterate.Cross
