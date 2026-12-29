module

public import DPS.Poles
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

namespace DPS
noncomputable section
open Polynomial
abbrev SQ := PowerSeries ℚ

def lin (b : ℚ) : ℚ[X] := 1 - Polynomial.C b * Polynomial.X
def geom (b : ℚ) (k : ℕ) : SQ :=
  PowerSeries.rescale b (PowerSeries.invOneSubPow ℚ k).val

theorem geom_step (b : ℚ) (k : ℕ) :
    (lin b : SQ) * geom b (k+1) = geom b k := by
  have h := congrArg (PowerSeries.rescale b)
    (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ k 1)
  simpa [lin,geom,PowerSeries.rescale_X] using h

theorem geom_cancel (b : ℚ) (k : ℕ) :
    (lin b : SQ)^k * geom b k = 1 := by
  induction k with
  | zero => simp [geom,PowerSeries.invOneSubPow_zero]
  | succ k ih => rw [pow_succ,mul_assoc,geom_step,ih]

def basis (k : ℕ) : ℚ[X] := (ascPochhammer ℚ k).comp (Polynomial.X + Polynomial.C 1)
theorem basis_degree (k : ℕ) : (basis k).natDegree = k := by
  rw [basis,natDegree_comp,ascPochhammer_natDegree,natDegree_X_add_C,mul_one]

theorem basis_coeff (k : ℕ) : (basis k).coeff k = 1 := by
  have h : (basis k).leadingCoeff = 1 := by
    rw [basis,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),leadingCoeff_X_add_C,
        (monic_ascPochhammer ℚ k).leadingCoeff,one_pow,one_mul]
  simpa [leadingCoeff,basis_degree] using h

theorem basis_eval (k n : ℕ) :
    (basis k).eval (n:ℚ) = (k.factorial : ℚ) * (k+n).choose k := by
  rw [basis,eval_comp,eval_add,eval_X,eval_C,← Nat.cast_succ,
    ascPochhammer_nat_eq_natCast_ascFactorial,Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,add_comm n]

theorem break_pole {a b : ℚ} (hab : a*b = 1) (p : ℚ[X]) :
    ∃ q : ℚ[X], p = Polynomial.C (p.eval a) + q * lin b := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p:=p) (a:=a)
  have hh : Polynomial.C a * lin b = -(Polynomial.X-Polynomial.C a) := by
    rw [lin,mul_sub,mul_one,← mul_assoc,← map_mul,hab,map_one,one_mul,neg_sub]
  refine ⟨-(q*Polynomial.C a),?_⟩
  rw [neg_mul,mul_assoc,hh,mul_neg,neg_neg,mul_comm q,← hq]; ring

theorem lin_degree {b : ℚ} (hb : b ≠ 0) : (lin b).natDegree = 1 := by
  rw [lin,natDegree_sub_eq_right_of_natDegree_lt (by
    rw [natDegree_one,natDegree_C_mul_X _ hb]; decide),natDegree_C_mul_X _ hb]

theorem mul_degree_bound (p q : ℚ[X]) (hq : q ≠ 0) : p.natDegree ≤ (p*q).natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  rw [natDegree_mul hp hq]; omega

/-- Degree and top coefficient of the eventually polynomial part of one
pole. The zero exponent case also covers arbitrary polynomial remainders. -/
theorem single_pole {a b : ℚ} (hab : a*b = 1) (k : ℕ) (p : ℚ[X]) :
    ∃ Q : ℚ[X], (∀ d ≥ k, Q.coeff d = 0) ∧
      (0 < k → Q.coeff (k-1) = p.eval a / (k-1).factorial) ∧
      ∀ n > p.natDegree, PowerSeries.coeff n ((p : SQ) * geom b k) =
        b^n * Q.eval (n:ℚ) := by
  induction k generalizing p with
  | zero =>
    refine ⟨0,by simp,by simp,?_⟩
    intro n hn
    simp [geom,PowerSeries.invOneSubPow_zero,Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt hn]
  | succ k ih =>
    obtain ⟨q,hq⟩ := break_pole hab p
    obtain ⟨Q,hd,_,hM⟩ := ih q
    refine ⟨Polynomial.C (p.eval a / k.factorial) * basis k + Q,?_,?_,?_⟩
    · intro d he
      rw [coeff_add,coeff_C_mul,hd _ (by omega),coeff_eq_zero_of_natDegree_lt
        (show (basis k).natDegree < d by rw [basis_degree]; omega),mul_zero,add_zero]
    · intro _
      rw [Nat.add_sub_cancel,coeff_add,coeff_C_mul,basis_coeff,hd _ le_rfl,mul_one,add_zero]
    · intro n hn
      have hb : b ≠ 0 := by intro h; simp [h] at hab
      have hl : lin b ≠ 0 := by
        intro h
        have hd := lin_degree hb
        simp [h] at hd
      have hh : q.natDegree ≤ p.natDegree := by
        apply (mul_degree_bound _ _ hl).trans
        rw [← sub_eq_of_eq_add' hq]
        exact (natDegree_sub_le ..).trans (by simp)
      have he : (p : SQ) * geom b (k+1) =
          PowerSeries.C (p.eval a) * geom b (k+1) + (q : SQ) * geom b k := by
        conv => lhs; rw [hq]
        rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,add_mul,mul_assoc,geom_step]
      rw [he,map_add,hM n (by omega),PowerSeries.coeff_C_mul,eval_add,eval_mul,eval_C,basis_eval]
      rw [geom,PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        PowerSeries.coeff_mk]
      have hf : (k.factorial : ℚ) ≠ 0 := by positivity
      rw [← mul_assoc (p.eval a / _),div_mul_cancel₀ _ hf]
      ring

theorem exact_degree {Q : ℚ[X]} {k : ℕ} {a : ℚ} (hd : ∀ d ≥ k+1, Q.coeff d = 0)
    (hc : Q.coeff k = a) (ha : a ≠ 0) :
    Q.natDegree = k ∧ Q.leadingCoeff = a := by
  have h : Q.natDegree ≤ k := by
    by_contra! hh
    have he := hd Q.natDegree hh
    have hq : Q = 0 := leadingCoeff_eq_zero.mp he
    simp [hq] at hh
  have he := natDegree_eq_of_le_of_coeff_ne_zero h (hc ▸ ha)
  exact ⟨he,by rw [leadingCoeff,he,hc]⟩
end
end DPS
