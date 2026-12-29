module

public import DPS.TailDegree
public import DPS.Permutations

@[expose] public section

/-! Unique cut by telescoping the contribution of all histories of
each possible prefix length. No reordering of infinite sums is needed. -/
namespace DPS
open Finset
variable {w : Word} {d : ℕ}

def follow (i j m : ℕ) (w : Word) :=
  if I w ≤ i ∧ J w = j then tails w.length (rank w) (i-I w) m else 0
def start (i j m : ℕ) (w : Word) := if cut w then follow i j m w else 0
def carry (i j m : ℕ) (w : Word) := follow i j m w - start i j m w

theorem carry_zero (hn : w ≠ []) (hv : Valid w) (i j m : ℕ) :
    carry i j m (push w 0) = if I w ≤ i ∧ J w = j then
      tails (w.length+1) w.length (i-I w) m else 0 := by
  have h := step_costs hv (Nat.zero_le _)
  have hl := last_push hv (Nat.zero_le _)
  have hh := List.length_pos_iff.mpr hn
  have hc : ¬cut (push w 0) := by simp [cut,hl,hh.ne']
  simp [carry,start,hc,follow,h.1,h.2.1 rfl,h.2.2.2 (Nat.zero_le _),rank,hl]

theorem carry_pos (hn : w ≠ []) (hv : Valid w) (hd : d ≤ w.length) (hd' : 0 < d)
    (k : ℕ) (hk : k = w.length-d) (i j m : ℕ) :
    carry i j m (push w d) =
      if I w ≤ i ∧ J w = j ∧ k ≤ rank w ∧ k ≤ i-I w then
        tails (w.length+1) k (i-I w-k) m else 0 := by
  have hl := last_push hv hd
  have hh := last_lt w hn
  have hs := rises_push hn hv hd
  by_cases ha : d ≤ last w
  · have hc : cut (push w d) := Or.inr ⟨hs.mpr ha,by omega⟩
    have hr : rank w < k := by unfold rank; omega
    simp [carry,start,hc,hr.not_ge]
  have hc : ¬cut (push w d) := by rw [cut,length_push,hs]; omega
  obtain ⟨hi,_,h,_⟩ := step_costs hv hd
  obtain ⟨hm,hj⟩ := h (by omega)
  have a : rank (push w d) = k := by simp [rank,hl,hk]
  have b : k ≤ rank w := by unfold rank; omega
  simp only [carry,start,hc,↓reduceIte,sub_zero,follow,a,hi,hm,← hk,hj,b,true_and,
    Nat.sub_sub,length_push]
  split_ifs <;> grind

theorem sum_carry (hn : w ≠ []) (hv : Valid w) (i j m : ℕ) :
    ∑ d ∈ range (w.length+1), carry i j m (push w d) = follow i j (m+1) w := by
  let g (k : ℕ) := if I w ≤ i ∧ J w = j ∧ k ≤ rank w ∧ k ≤ i-I w then
        tails (w.length+1) k (i-I w-k) m else 0
  rw [sum_range_succ',carry_zero hn hv]
  have e : ∑ d ∈ range w.length, carry i j m (push w (d+1)) = ∑ k ∈ range w.length, g k := by
    rw [← sum_range_reflect g]
    refine sum_congr rfl ?_
    intro d hd; rw [mem_range] at hd
    exact carry_pos hn hv (by omega) (by omega) _ (by omega) i j m
  rw [e]
  have eq : ∑ k ∈ range w.length, g k = ∑ k ∈ range (i-I w+1), g k := by
    rcases le_total w.length (i-I w+1) with h|h
    · apply sum_subset (range_mono h)
      intro k _ hk; rw [mem_range] at hk
      have : ¬ k ≤ rank w := by unfold rank; have := List.length_pos_iff.mpr hn; omega
      simp [g,this]
    · symm; apply sum_subset (range_mono h)
      intro k _ hk; rw [mem_range] at hk
      simp [g,show ¬k ≤ i-I w by omega]
  rw [eq,sum_range_succ',follow,tails]
  by_cases h : I w ≤ i ∧ J w = j
  · have h₁ (k : ℕ) (hk : k ∈ range (i-I w)) :
        g (k+1) = if k < rank w then tails (w.length+1) (k+1) (i-I w-(k+1)) m else 0 := by
      simp [g,h.1,h.2,show k+1 ≤ i-I w from mem_range.mp hk]
    rw [sum_congr rfl h₁,ite_eq_left h,ite_eq_left h]
    simp [g,h.1,h.2,add_comm,add_assoc]
  · have hz (k : ℕ) : g k = 0 := ite_eq_right (fun a => h ⟨a.1,a.2.1⟩)
    simp [hz,h]

def prefixSum (i j p m : ℕ) := ∑ w ∈ codes p, start i j m w

theorem telescope (i j p m : ℕ) : (if p = 0 then 0 else ∑ w ∈ codes p, follow i j m w) =
    ∑ a ∈ range (p+1), prefixSum i j a (m+(p-a)) := by
  induction p generalizing m with
  | zero => simp [prefixSum,codes,start,cut,rises]
  | succ p ih =>
    rw [sum_range_succ,Nat.sub_self,Nat.add_zero,ite_eq_right (Nat.succ_ne_zero _)]
    have e : ∑ a ∈ range (p+1), prefixSum i j a (m+(p+1-a)) =
        (if p = 0 then 0 else ∑ w ∈ codes p, follow i j (m+1) w) := by
      rw [ih]
      apply sum_congr rfl
      intro a ha
      rw [mem_range] at ha
      congr 1; omega
    rw [e,← sub_eq_iff_eq_add,prefixSum,← sum_sub_distrib]
    change ∑ w ∈ codes (p+1), carry i j m w = _
    by_cases h : p = 0
    · subst p; simp [show codes 1 = {[0]} by decide,carry,start,cut]
    rw [sum_push,sum_comm,ite_eq_right h]
    apply sum_congr rfl
    intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    rw [← hl]
    exact sum_carry (List.ne_nil_of_length_pos (by omega)) hv _ _ _

theorem cut_count_all (i j n : ℕ) : PowerSeries.coeff n (V i j) =
    ∑ p ∈ range (n+1), prefixSum i j p (n-p) := by
  rw [V_eq,W,coeff_enum]
  have h := telescope i j n 0
  simp only [Nat.zero_add] at h
  rw [← h]
  have e (w : Word) : wt i j 0 w = follow i j 0 w := by
    unfold wt follow; rw [tails]; split_ifs <;> grind
  simp_rw [e]

end DPS
