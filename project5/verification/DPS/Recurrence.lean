module

public import DPS.Counting

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j n t d k : ℕ}

def diff (i j t : ℕ) (w : Word) := wt i j t w - part i j t w
def paid (i j t : ℕ) := ∑ k ∈ range i, if t ≤ k+1 then W (i-(k+1)) j (k+1) else 0

theorem record_term (hn : w ≠ []) (hv : Valid w) (i j t : ℕ) :
    diff i j t (push w 0) = if t ≤ w.length then wt i j 0 w else 0 := by
  have h := step_costs hv (Nat.zero_le _)
  have hl := last_push hv (Nat.zero_le _)
  have hh := List.length_pos_iff.mpr hn
  have hc : ¬cut (push w 0) := by simp [cut,hl,hh.ne']
  simp [diff,part,hc,wt,h.1,h.2.1 rfl,h.2.2.2 (Nat.zero_le _),rank,hl]
  grind

theorem descent_term (hn : w ≠ []) (hv : Valid w) (hd : d ≤ w.length)
    (hd' : 0 < d) (hk : k = w.length - d) (i j t : ℕ) :
    diff i j t (push w d) = if k ≤ i ∧ t ≤ k then wt (i-k) j k w else 0 := by
  have hl := last_push hv hd
  have hh := last_lt w hn
  have hs := rises_push hn hv hd
  by_cases ha : d ≤ last w
  · have hc : cut (push w d) := Or.inr ⟨hs.mpr ha,by omega⟩
    have hr : rank w < k := by unfold rank; omega
    simp [diff,part,hc,wt,hr.not_ge]
  have hc : ¬cut (push w d) := by
    rw [cut,length_push,hs]; omega
  obtain ⟨hi,_,h,_⟩ := step_costs hv hd
  obtain ⟨hm,hj⟩ := h (by omega)
  have a : rank (push w d) = k := by simp [rank,hl,hk]
  have b : k ≤ rank w := by unfold rank; omega
  simp only [diff,part,hc,↓reduceIte,sub_zero,wt,a,hi,hm,← hk,hj,b,true_and]
  split_ifs <;> grind

theorem noncut_sum (hn : w ≠ []) (hv : Valid w) (i j t : ℕ) :
    ∑ d ∈ range (w.length+1), diff i j t (push w d) =
      (if t ≤ w.length then wt i j 0 w else 0) +
      (if t = 0 then wt i j 0 w else 0) +
      ∑ k ∈ range i, if t ≤ k+1 then wt (i-(k+1)) j (k+1) w else 0 := by
  rw [sum_range_succ',record_term hn hv,add_comm,add_assoc]
  congr 1
  let g (k : ℕ) := if k ≤ i ∧ t ≤ k then wt (i-k) j k w else 0
  have e : ∑ d ∈ range w.length, diff i j t (push w (d+1)) = ∑ k ∈ range w.length, g k := by
    rw [← sum_range_reflect g]
    apply sum_congr rfl
    intro d hd
    rw [mem_range] at hd
    exact descent_term hn hv (by omega) (by omega) (by omega) i j t
  have eq : ∑ k ∈ range w.length, g k = ∑ k ∈ range (i+1), g k := by
    rcases le_total w.length (i+1) with h|h
    · apply sum_subset (range_mono h)
      intro k _ hk
      rw [mem_range] at hk
      have : ¬ k ≤ rank w := by unfold rank; have := List.length_pos_iff.mpr hn; omega
      simp [g,wt,this]
    · symm; apply sum_subset (range_mono h)
      intro k _ hk
      rw [mem_range] at hk
      simp [g,show ¬k ≤ i by omega]
  rw [e,eq,sum_range_succ',add_comm]
  congr 1
  · simp [g]
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    simp [g,show k+1 ≤ i by omega]

/-- Aggregate by the lower bound on the final rank. P handles the singleton
and the steps U, R the new record, and paid sums the positive descents. -/
theorem W_rec (i j t : ℕ) :
    W i j t = P i j t + X * (R i j t + (if t = 0 then W i j 0 else 0) + paid i j t) := by
  rw [← sub_eq_iff_eq_add']
  ext n
  rw [W,P,map_sub,coeff_enum,coeff_enum,X]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Nat.succ_ne_zero,↓reduceIte,← sum_sub_distrib]
    change ∑ w ∈ codes (n+1), diff i j t w = _
    simp only [R,paid,map_add,map_sum,apply_ite (PowerSeries.coeff n),W,coeff_enum,map_zero]
    by_cases hz : n = 0
    · subst n
      simp [show codes 1 = {[0]} by decide,diff,part,cut]
    simp only [hz,↓reduceIte]
    rw [sum_push,sum_comm]
    have e : ∀ w ∈ codes n, ∑ d ∈ range (n+1), diff i j t (push w d) =
        (if t ≤ w.length then wt i j 0 w else 0) +
        (if t = 0 then wt i j 0 w else 0) +
        ∑ k ∈ range i, if t ≤ k+1 then wt (i-(k+1)) j (k+1) w else 0 := by
      intro w hw
      obtain ⟨hl,hv⟩ := mem_codes.mp hw
      rw [← hl]
      exact noncut_sum (List.ne_nil_of_length_pos (by omega)) hv i j t
    rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,sum_ite_irrel,sum_const_zero,
      sum_comm (s:=codes n) (t:=range i)]
    simp only [sum_ite_irrel,sum_const_zero]

theorem V_rec (i j : ℕ) :
    A * W i j 0 = P i j 0 + X * paid i j 0 := by
  have h := W_rec i j 0
  have he : R i j 0 = W i j 0 := by simp [R,W]
  rw [he,ite_eq_left rfl] at h
  unfold A
  calc
    _ = W i j 0 - 2 * X * W i j 0 := by ring
    _ = _ := by nth_rw 1 [h]; ring

end
end DPS
