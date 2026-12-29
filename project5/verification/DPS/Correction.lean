module

public import DPS.Cut

@[expose] public section

namespace DPS
noncomputable section
open Finset PowerSeries

def block (a j k p : ℕ) : S :=
  ∑ w ∈ codes p, if cut w ∧ I w = a ∧ J w = j then T p (rank w) k else 0

def fixup (a j k p : ℕ) : S :=
  ∑ w ∈ codes p, if cut w ∧ I w = a ∧ J w = j then T p (rank w) k - star k else 0

def adjusted (a j k : ℕ) :=
  P a j 0 * star k + ∑ p ∈ range (k+j+1), DPS.X^p * fixup a j k p

theorem long_fix (a j k p : ℕ) (hp : k+j < p) : fixup a j k p = 0 := by
  unfold fixup
  apply sum_eq_zero
  intro w hw
  obtain ⟨hl,hv⟩ := mem_codes.mp hw
  split
  next h =>
    have := cut_last hv h.1
    rw [T_star (by omega) (by unfold rank; omega),sub_self]
  · rfl

theorem fix_coeff (a j k p n : ℕ) : coeff n (fixup a j k p) =
    coeff n (block a j k p) - coeff p (P a j 0) * coeff n (star k) := by
  rw [fixup,block,P,coeff_enum]
  by_cases hp : p = 0
  · subst p; simp [codes,cut,rises]
  rw [ite_eq_right hp,map_sum,map_sum,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [part,wt,zero_le,true_and]
  split_ifs <;> simp_all

theorem adjusted_coeff (a j k n : ℕ) :
    coeff n (adjusted a j k) = ∑ p ∈ range (n+1), coeff (n-p) (block a j k p) := by
  have h : coeff n (∑ p ∈ range (k+j+1), DPS.X^p * fixup a j k p) =
      ∑ p ∈ range (n+1), coeff (n-p) (fixup a j k p) := by
    rw [map_sum]
    let m := max n (k+j)
    trans ∑ p ∈ range (m+1), coeff n (DPS.X^p * fixup a j k p)
    · apply sum_subset (range_mono (by unfold m; omega))
      intro p _ hp
      rw [mem_range] at hp
      rw [long_fix a j k p (by omega),mul_zero,map_zero]
    · rw [← sum_subset (range_mono (show n+1 ≤ m+1 by unfold m; omega))
        (f:=fun p => coeff n (DPS.X^p * fixup a j k p)) (by
          intro p _ hp; rw [mem_range] at hp
          rw [DPS.X,coeff_X_pow_mul',ite_eq_right (by omega)])]
      refine sum_congr rfl ?_
      intro p hp; rw [mem_range] at hp
      rw [DPS.X,coeff_X_pow_mul',ite_eq_left (by omega)]
  rw [adjusted,map_add,h,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [fix_coeff,add_comm,sub_add_cancel]

theorem block_sum (i j p m : ℕ) : prefixSum i j p m =
    ∑ a ∈ range (i+1), coeff m (block a j (i-a) p) := by
  simp only [prefixSum,block,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have hl := (mem_codes.mp hw).1
  by_cases h : I w ≤ i
  · rw [sum_eq_single_of_mem (I w) (mem_range.mpr (by omega))]
    · unfold start follow
      split_ifs <;> simp_all [T]
    · intro b _ hb; simp [Ne.symm hb]
  · rw [sum_eq_zero]
    · simp [start,follow,h]
    · intro b hb
      rw [mem_range] at hb
      simp [show I w ≠ b by omega]

/-- Equation (5). The correction runs over *all* short prefixes. -/
theorem assemble (i j : ℕ) :
    V i j = ∑ a ∈ range (i+1), adjusted a j (i-a) := by
  ext n
  rw [cut_count_all,map_sum]
  simp_rw [adjusted_coeff,block_sum]
  rw [sum_comm]

end
end DPS
