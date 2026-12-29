module

public import DPS.Euler

@[expose] public section

namespace DPS
noncomputable section
open Finset PowerSeries

/-- The polynomial f_m, embedded in rational power series. At m=0
the unique empty permutation contributes one. -/
def fSeries (m : ℕ) : SQ :=
  ∑ p : Perm m, if raj (word p) - maj (word p) = 0 then
    PowerSeries.X ^ (raj (word p) - inv (word p)) else 0

theorem f_codes (m : ℕ) :
    fSeries m = ∑ v ∈ codes m, if J v = 0 then PowerSeries.X ^ I v else 0 := by
  rw [fSeries,← all_codes,sum_image code_inj.injOn]
  refine sum_congr rfl ?_
  intro p _
  have h := defect_sum (nodup_word p)
  unfold code
  rw [show raj (word p) - inv (word p) = I (encode (word p)) by omega,
    show raj (word p) - maj (word p) = J (encode (word p)) by omega]

@[simp] theorem f_zero : fSeries 0 = 1 := by simp [f_codes,codes,I,J]

theorem boundary_term (i m : ℕ) :
    coeff i (PowerSeries.X^m * (fSeries m * gapSeries m)) = (completions i m [] : ℚ) := by
  rw [f_codes,sum_mul,mul_sum,map_sum,completion_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : J w = 0
  · rw [ite_eq_left h,← mul_assoc,← pow_add,coeff_X_pow_mul',gapSeries,coeff_mk]
    simp [h]
  · simp [h]

/-- The sum over m is defined coefficientwise. The factor z^m makes
the terms m > i vanish in degree i. -/
def boundarySeries : SQ := PowerSeries.mk fun i =>
  ∑ m ∈ range (i+1), coeff i (PowerSeries.X^m * (fSeries m * gapSeries m))

theorem boundary_eq : boundarySeries = PowerSeries.mk baseCount := by
  ext i
  simp only [boundarySeries,coeff_mk,boundary_term,baseCount]

def coreSeries (j : ℕ) : SQ := PowerSeries.mk fun i => (C i j : ℚ)

/-- Theorem 6.1 (6), after clearing the power of D∞. Theorems
gap_inverse and euler_limit identify every inverse and the limit. -/
theorem partition_formula (j : ℕ) (hj : 1 ≤ j) :
    infinity^(j-1) * coreSeries j = boundarySeries := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [coreSeries,boundary_eq,Nat.succ_sub_one]
  simp_rw [C_recurrence]
  exact layers_euler baseCount r

/-- The constant term test also guarantees uniqueness in (6). -/
theorem infinity_unit : IsUnit infinity := by
  have h := infinity_step (fun i => if i=0 then 1 else 0)
  have he : PowerSeries.mk (fun i => if i=0 then (1:ℚ) else 0) = 1 := by
    ext n; rw [coeff_mk,coeff_one]
  rw [he] at h
  exact ⟨⟨infinity,_,h,(mul_comm _ _).trans h⟩,rfl⟩

end
end DPS
