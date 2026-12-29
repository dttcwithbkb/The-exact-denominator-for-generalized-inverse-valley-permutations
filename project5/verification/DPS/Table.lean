module

public import DPS.FinalRecord
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DPS
noncomputable section
open Finset

theorem av_one : av 1 = {[0]} := by decide
theorem av_two : av 2 = {[0,0],[1,0]} := by decide
theorem av_three : av 3 = {[0,0,0],[0,1,0],[1,0,0],[1,1,0],[2,1,0]} := by decide

theorem earlier_zero (h : ℕ) : Nseries (selectH h) 0 = 0 := by
  rw [earlier_sum]; simp

theorem earlier_one (h : ℕ) :
    Nseries (selectH h) 1 = if 1 = h then X * ascentSeries 1 0 else 0 := by
  rw [earlier_sum]
  simp [sum_range_succ,av_zero,summand,J,selectH,above,H]

theorem earlier_two :
    Nseries (selectH 1) 2 = X * ascentSeries 1 1 ∧
    Nseries (selectH 2) 2 = X * ascentSeries 2 0 + X^2 * ascentSeries 1 0 := by
  rw [earlier_sum,earlier_sum]
  norm_num [sum_range_succ,av_zero,av_one,summand,J,selectH,above,H,dj,inc,first]

theorem earlier_three :
    Nseries (selectH 1) 3 = X * ascentSeries 1 2 := by
  rw [earlier_sum]
  norm_num [sum_range_succ,av_zero,av_one,av_two,summand,J,selectH,above,H,dj,inc,first,E]

theorem P03_sum :
    P 0 3 0 = X * (ascentSeries 1 2 + ascentSeries 2 1 + ascentSeries 3 0)
      + X^2 * ascentSeries 1 1 + X^3 * (2 * ascentSeries 1 0) := by
  rw [maximum_formula (by decide)]
  norm_num [sum_range_succ,av_zero,av_one,av_two,summand,J,H,dj,inc,first,E]
  ring

theorem P04_sum :
    P 0 4 0 = X * (ascentSeries 1 3 + ascentSeries 2 2 + ascentSeries 3 1 + ascentSeries 4 0)
      + X^2 * (ascentSeries 1 2 + ascentSeries 2 0) +
      X^3 * (2 * ascentSeries 1 1) + X^4 * (4 * ascentSeries 1 0) := by
  rw [maximum_formula (by decide)]
  norm_num [sum_range_succ,av_zero,av_one,av_two,av_three,summand,J,H,dj,inc,first,E]
  ring

theorem W_h0 (h : ℕ) : B^(h+1) * ascentSeries (h+1) 0 = X^(h+2) := by
  induction h with
  | zero =>
    rw [pow_one,ascent_recurrence,earlier_zero,ascent_zero]
    simp [pow_two]
  | succ h ih =>
    rw [pow_succ,mul_assoc,ascent_recurrence,earlier_zero]
    simp only [mul_zero,zero_add,Nat.succ_ne_zero,false_and,↓reduceIte,add_zero]
    rw [mul_left_comm,ih,← pow_succ',show h+1+2 = h+2+1 by omega]

theorem W_h1 (h : ℕ) : B^(h+1) * ascentSeries (h+1) 1 = X^(h+3) := by
  induction h with
  | zero =>
    rw [pow_one,ascent_recurrence,earlier_one,ite_eq_left rfl,ascent_zero]
    have he : B * ascentSeries 1 0 = X^2 := by simpa using W_h0 0
    simp [mul_left_comm B X,he,pow_succ']
  | succ h ih =>
    rw [pow_succ,mul_assoc,ascent_recurrence,earlier_one,ite_eq_right (by omega)]
    simp only [mul_zero,zero_add,Nat.succ_ne_zero,false_and,↓reduceIte,add_zero]
    rw [mul_left_comm,ih,← pow_succ',show h+1+3 = h+3+1 by omega]

theorem W_12 : B * ascentSeries 1 2 = X^4 := by
  have he : B * ascentSeries 1 1 = X^3 := by simpa using W_h1 0
  rw [show (1:ℕ) = 0+1 by rfl,ascent_recurrence,earlier_two.1,ascent_zero]
  simp [mul_left_comm B X,he,pow_succ']

theorem W_13 : B * ascentSeries 1 3 = X^5 := by
  rw [show (1:ℕ) = 0+1 by rfl,ascent_recurrence,earlier_three,ascent_zero]
  simp [mul_left_comm B X,W_12,pow_succ']

theorem W_22 : B^2 * ascentSeries 2 2 = 2 * X^4 := by
  have a : B * ascentSeries 1 0 = X^2 := by simpa using W_h0 0
  have b : B^2 * ascentSeries 2 0 = X^3 := W_h0 1
  have e := ascent_recurrence 1 2
  rw [earlier_two.2,ite_eq_right (by decide),add_zero] at e
  have ha := W_12
  unfold B at *
  linear_combination (1-X) * e + X * b + X^2 * (1-X) * a + X * ha

theorem P03 : B^3 * P 0 3 0 = X^5 * (4*B^2 + B + 1) := by
  rw [P03_sum]
  linear_combination X*B^2*W_12 + X*B*W_h1 1 + X*W_h0 2 +
    X^2*B^2*W_h1 0 + 2*X^3*B^2*W_h0 0

theorem P04 : B^4 * P 0 4 0 = 8*X^6*B^3 + 3*X^5*B^2 + X^6*B + X^6 := by
  rw [P04_sum]
  linear_combination X*B^3*W_13 + X*B^2*W_22 + X*B*W_h1 2 + X*W_h0 3 +
    X^2*B^3*W_12 + X^2*B^2*W_h0 1 + 2*X^3*B^3*W_h1 0 + 4*X^4*B^3*W_h0 0

/-- Both entries in the sign convention of the manuscript, including X^5. -/
theorem V03 : (2*X-1)*(X-1)^3 * V 0 3 = X^5 * (4*X^2 - 9*X + 6) := by
  have h := P03
  rw [← V_zero_left] at h
  unfold B A at h
  linear_combination h

theorem V04 : (2*X-1)*(X-1)^4 * V 0 4 = X^5 * (2*X-3) * (4*X^3-6*X^2+2*X+1) := by
  have h := P04
  rw [← V_zero_left] at h
  unfold B A at h
  linear_combination -h

end
end DPS
