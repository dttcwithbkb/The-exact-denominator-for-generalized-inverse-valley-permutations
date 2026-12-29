module

public import DPS.Permutations
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace DPS
noncomputable section
open Polynomial

def den (i j : ℕ) : Poly := (1 - 2 * Polynomial.X)^(i+1) * (1 - Polynomial.X)^j

theorem coe_two : ((2 : Poly) : S) = 2 := by
  rw [← one_add_one_eq_two,Polynomial.coe_add,Polynomial.coe_one,one_add_one_eq_two]

theorem coe_den (i j : ℕ) : (den i j : S) = A^(i+1) * B^j := by
  simp [den,coe_two,A,B,DPS.X]

theorem coprime_linear (p : ℚ[X]) (a b : ℚ) (ha : a*b = 1) (h : p.eval a ≠ 0) :
    IsCoprime p (1 - C b * Polynomial.X) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p:=p) (a:=a)
  have eq : p + (q*C a) * (1-C b * Polynomial.X) = C (p.eval a) := by
    have hm : C a * (1-C b*Polynomial.X) = -(Polynomial.X-C a) := by
      rw [mul_sub,mul_one,← mul_assoc,← map_mul,ha,map_one,one_mul,neg_sub]
    rw [mul_assoc,hm,mul_neg,mul_comm q,← hq]
    ring
  refine ⟨C (p.eval a)⁻¹,C (p.eval a)⁻¹ * (q*C a),?_⟩
  rw [mul_assoc,← mul_add,eq,← map_mul,inv_mul_cancel₀ h,map_one]

theorem reduced {p : Poly} (i j : ℕ) (h : 0 < atQ (1/2) p)
    (g : 0 < j → 0 < (-1 : ℚ)^i * atQ 1 p) :
    IsCoprime (p.map (Int.castRingHom ℚ)) ((den i j).map (Int.castRingHom ℚ)) := by
  have he (x : ℚ) : (p.map (Int.castRingHom ℚ)).eval x = atQ x p := eval_map _ _
  have ha := coprime_linear (p.map (Int.castRingHom ℚ)) (1/2) 2 (by norm_num)
    (by rw [he]; exact h.ne')
  simp only [den,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_X]
  apply IsCoprime.mul_right
  · apply IsCoprime.pow_right; norm_num at ha ⊢; exact ha
  by_cases hj : j = 0
  · rw [hj,pow_zero]; exact isCoprime_one_right
  have hb := coprime_linear (p.map (Int.castRingHom ℚ)) 1 1 (by norm_num) (by
    rw [he]
    intro hz
    have hf := g (by omega)
    rw [hz,mul_zero] at hf
    exact (lt_irrefl _ hf))
  apply IsCoprime.pow_right
  simpa using hb

/-- Theorem 1.1. All quantifiers refer to the original count on Fin n permutations. -/
theorem exact_denominator (i j : ℕ) :
    ∃ p : Poly, (den i j : S) * V i j = (p : S) ∧
      p.natDegree ≤ 3*i + max 1 (3*j) ∧
      IsCoprime (p.map (Int.castRingHom ℚ)) ((den i j).map (Int.castRingHom ℚ)) ∧
      0 < atQ (1/2) p ∧ (0 < j → 0 < (-1 : ℚ)^i * atQ 1 p) := by
  obtain ⟨p,hp,hd,ha,hb⟩ := code_exact i j
  exact ⟨p,by rw [V_eq,coe_den]; exact hp.symm,hd,reduced i j ha hb,ha,hb⟩

/-- Conjecture 5.11, equation (25), in the original sign convention.
The denominator has constant term ±1, so multiplication here is reversible. -/
theorem conjecture_5_11 (i j : ℕ) :
    ∃ h : ℤ[X], (↑((2 * Polynomial.X - 1)^(i+1) * (Polynomial.X - 1)^j : ℤ[X]) : S) *
      V i j = (h : S) := by
  obtain ⟨p,he,_⟩ := exact_denominator i j
  refine ⟨(-1)^(i+j+1) * p,?_⟩
  have h : (2 * Polynomial.X - 1)^(i+1) * (Polynomial.X - 1)^j =
      (-1)^(i+j+1) * den i j := by
    rw [den,show i+j+1 = i+1+j by omega,pow_add (-1 : Poly) (i+1) j,mul_mul_mul_comm,
      ← mul_pow,← mul_pow,neg_one_mul,neg_one_mul,neg_sub,neg_sub]
  rw [h,Polynomial.coe_mul,mul_assoc,he,Polynomial.coe_mul]
end
end DPS
