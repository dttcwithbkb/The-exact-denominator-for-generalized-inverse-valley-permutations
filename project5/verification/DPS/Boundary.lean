module

public import DPS.Exit
public import DPS.Layers

@[expose] public section

namespace DPS
open Finset
variable {w : Word} {i : ℕ}

theorem ways_complete (hw : 0 < H w) (hc : Canon w)
    (hn : H w+1+i ≤ w.length) (u : Word) (n : ℕ) :
    completions i n u =
    if cost u ≤ i ∧ J₀ u = 0 then ways (extend w u) (i-cost u) 0 n else 0 := by
  have hne := List.ne_nil_of_length_pos (show 0 < w.length by omega)
  induction n generalizing u with
  | zero =>
    have h (u : Word) : 0 < last (extend w u) := by
      induction u with
      | nil => rw [extend_nil,last_cons hne,ite_eq_left (Nat.zero_le _)]; omega
      | cons c u ih =>
        rw [extend_cons,last_cons (List.ne_nil_of_length_pos (by simp [extend]))]; omega
    simp only [completions,box,sum_singleton,List.nil_append,hit,ways,Done,h,true_and]
    split_ifs <;> grind
  | succ n ih =>
    rw [complete_step]
    simp_rw [ih]
    split
    next ok =>
      let step (c : ℕ) := if Fits (extend w u) (i-cost u) 0 c then
        ways (c :: extend w u) (i-cost u - di (extend w u) c) (0-dj (extend w u) c) n else 0
      rw [ways]
      have high (c : ℕ) (h : H w+2+(i+1) ≤ c) : step c = 0 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show H w+2 ≤ c by omega)
        subst c
        have hh := digit_le (a :: u) a List.mem_cons_self
        rw [cost_cons] at hh
        have := extend_cost hc hne u a
        exact ite_eq_right (by unfold Fits; omega)
      have sn : H w+2+(i+1) ≤ (extend w u).length+1 := by simp [extend]; omega
      have hr : ∑ c ∈ range ((extend w u).length+1), step c =
          ∑ c ∈ range (i+1), step (H w+2+c) := by
        rw [← sum_subset (range_mono sn) (f:=step) (by
          intro c _ h; exact high c (by rw [mem_range] at h; omega)),sum_range_add]
        rw [sum_eq_zero,zero_add]
        intro c hl
        have := extend_low hc hne hw u (mem_range.mp hl)
        exact ite_eq_right (by unfold Fits; omega)
      refine Eq.trans ?_ hr.symm
      apply sum_congr rfl
      intro a ha
      obtain ⟨head,up⟩ := extend_cost hc hne u a
      have he : (cost (a :: u) ≤ i ∧ J₀ (a :: u) = 0) ↔
          Fits (extend w u) (i-cost u) 0 (H w+2+a) := by
        rw [cost_cons,J₀,Fits,head,up]; omega
      unfold step
      rw [if_congr he rfl rfl,extend_cons,cost_cons,head,Nat.sub_sub]
      simp
    next bad =>
      apply sum_eq_zero
      intro c _
      exact ite_eq_right (by rw [cost_cons,J₀]; omega)

def baseCount (i : ℕ) : ℚ := ∑ m ∈ range (i+1), (completions i m [] : ℚ)

theorem end_counts : EndCounts baseCount := by
  intro w i hw hc hl hn
  have hb : ¬Good (0 :: w) := by simp [Good,H,inc,hw.ne']
  obtain ⟨_,_,⟨p,he,hd,_⟩,_⟩ := terminal hb i 0
  refine ⟨p,he,?_⟩
  change Polynomial.eval₂ _ _ p = _
  rw [Polynomial.eval₂_eq_sum_range' _ (show p.natDegree < i+1 by omega),baseCount]
  apply sum_congr rfl
  intro m _
  rw [← Polynomial.coeff_coe,he,L,PowerSeries.coeff_mk,ways_complete hw hc hn]
  simp [cost,I,J₀]

theorem C_recurrence (i r : ℕ) : (C i (r+1) : ℚ) = layers baseCount r i :=
  C_layers end_counts i r
end DPS
