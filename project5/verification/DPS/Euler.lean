module

public import DPS.GapCount
public import DPS.PartialFractions

@[expose] public section

namespace DPS
noncomputable section
open Finset PowerSeries

/-- The finite Euler products D_m and their coefficientwise limit. -/
def euler (m : ℕ) : SQ := ∏ t ∈ range m, (1 - PowerSeries.X^(t+1))
def infinity : SQ := PowerSeries.mk (fun i => coeff i (euler i))
def gapSeries (m : ℕ) : SQ := PowerSeries.mk (gapNum m)

theorem euler_succ (m : ℕ) :
    euler (m+1) = euler m * (1 - PowerSeries.X^(m+1)) := by
  unfold euler; rw [prod_range_succ]

theorem euler_limit {i m : ℕ} (h : i ≤ m) :
    coeff i infinity = coeff i (euler m) := by
  rw [infinity,coeff_mk]
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [euler_succ,mul_sub,mul_one,map_sub,coeff_mul_X_pow',ite_eq_right (by omega),sub_zero,ih]

theorem gap_inverse (m : ℕ) : euler m * gapSeries m = 1 := by
  induction m with
  | zero =>
    simp only [euler,range_zero,prod_empty,one_mul]
    ext k
    rw [gapSeries,coeff_mk,coeff_one]
    by_cases h : k = 0
    · subst k
      have he : gaps 0 0 = {[]} := by ext g; cases g <;> simp [mem_gaps,Sorted]
      simp [gapNum,he]
    · have he : gaps 0 k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro g hg
        obtain ⟨hl,_,hs⟩ := mem_gaps.mp hg
        rw [List.eq_nil_of_length_eq_zero hl,List.sum_nil] at hs
        exact h hs.symm
      simp [gapNum,h,he]
  | succ m ih =>
    suffices (1-PowerSeries.X^(m+1))*gapSeries (m+1) = gapSeries m by
      rw [euler_succ,mul_assoc,this,ih]
    ext i
    rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',gapSeries,gapSeries,coeff_mk,
      coeff_mk,coeff_mk,gap_step,add_sub_cancel_right]

theorem piles_step (f : ℕ → ℚ) (b i : ℕ) :
    piles f (b+1) i = piles f b i + if b+1 ≤ i then piles f (b+1) (i-(b+1)) else 0 := by
  rw [piles,sum_range_succ,← add_assoc,← piles]
  split_ifs <;> first | rfl | omega

theorem piles_euler (f : ℕ → ℚ) (m : ℕ) :
    euler m * PowerSeries.mk (piles f m) = PowerSeries.mk f := by
  induction m with
  | zero =>
    simp [euler,show piles f 0 = f from funext (piles_zero f)]
  | succ m ih =>
    suffices (1-PowerSeries.X^(m+1))*PowerSeries.mk (piles f (m+1)) = PowerSeries.mk (piles f m) by
      rw [euler_succ,mul_assoc,this,ih]
    ext i
    rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',coeff_mk,coeff_mk,coeff_mk,
      piles_step,add_sub_cancel_right]

theorem infinity_step (f : ℕ → ℚ) :
    infinity * PowerSeries.mk (fun i => piles f i i) = PowerSeries.mk f := by
  ext i
  conv => rhs; rw [← piles_euler f i]
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  rw [mem_antidiagonal] at hp
  rw [euler_limit (show p.1 ≤ i by omega),coeff_mk,coeff_mk]
  congr 1
  rw [piles_eq,piles_eq f i (p.2),min_self,min_eq_right (by omega)]

theorem layers_euler (f : ℕ → ℚ) (r : ℕ) :
    infinity ^ r * PowerSeries.mk (layers f r) = PowerSeries.mk f := by
  induction r with
  | zero => simp [layers]
  | succ r ih => rw [pow_succ,mul_assoc,layers,infinity_step,ih]

end
end DPS
