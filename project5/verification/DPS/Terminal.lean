module

public import DPS.Left

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j c : ℕ}

/-- A sufficient witness of nonemptiness for the final part of the left recursion. -/
def Ready (w : Word) (i j : ℕ) := Done w i j ∨
  ∃ c ≤ w.length, di w c = i ∧ dj w c = j ∧ 0 < last (c :: w)

/-- Once Good fails, there are no more free steps. -/
theorem terminal (hb : ¬Good w) (i j : ℕ) :
    Pos (L w i j) (i+j) (Ready w i j) := by
  suffices ∀ n w i j, ¬Good w → i+j ≤ n → Pos (L w i j) n (Ready w i j) from
    this _ w i j hb le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w i j hb h
    rw [left_eq]
    have left : Pos (if Done w i j then 1 else 0) n (Done w i j) := by
      split
      · exact Pos.one
      · exact Pos.zero ‹_›
    by_cases hn : n = 0
    · have z (c : ℕ) : nextL w i j c = 0 := by
        have := bad_cost hb c
        unfold nextL
        exact ite_eq_right (by unfold Fits; omega)
      simp only [z,sum_const_zero,mul_zero,add_zero]
      apply left.weaken le_rfl
      rintro (hd|⟨c,_,a,b,_⟩)
      · exact hd
      · have := bad_cost hb c
        omega
    let q (c : ℕ) := di w c = i ∧ dj w c = j ∧ 0 < last (c :: w)
    have step (c : ℕ) (_ : c ∈ range (w.length+1)) : Pos (nextL w i j c) (n-1) (q c) := by
      unfold nextL
      split
      next hf =>
        have := bad_cost hb c
        unfold Fits at hf
        apply (ih (n-1) (by omega) _ _ _ (fun hg => hb (good_prev hg)) (by omega)).weaken le_rfl
        rintro ⟨ha,hb,hl⟩
        exact Or.inl ⟨hl,by omega,by omega⟩
      next hf => exact Pos.zero (by unfold q Fits at *; omega)
    have right := (Pos.sum step (P:= ∃ c ≤ w.length, q c) (by simp)).xmul
      (e:=n) (by omega)
    exact left.add right

theorem canon_up (hw : w ≠ []) (hc : Canon w) (ha : H w ≤ c) (hb : c ≤ H w + 1) :
    H (c :: w) = c ∧ Canon (c :: w) ∧ di w c = 0 ∧ dj w c = 0 := by
  have h : H (c :: w) = c := by rw [H,inc,hc.1]; split <;> omega
  have he : E w c = c := by rw [canon_E hw hc]; omega
  simp [Canon,di,dj,h,E,he]

theorem canon_next (hw : w ≠ []) (hc : Canon w) (ha : H w ≤ c) :
    Good (c :: w) := by
  have h : H (c :: w) ≤ c := by rw [H,inc,hc.1]; split <;> omega
  rw [Good,first_cons,E,ite_eq_right (by omega),canon_E hw hc]
  have := h_bounds w c
  omega

theorem canon_loop (hw : w ≠ []) (hc : Canon w) (hh : 0 < H w) (hl : last w = 0)
    (hs : H w + 1 + i ≤ w.length) (j : ℕ) : nextL w i j (H w) = L w i j := by
  obtain ⟨h,cc,a,b⟩ := canon_up hw hc le_rfl (Nat.le_succ _)
  simp only [nextL,Fits,a,b,zero_le,and_self,↓reduceIte,Nat.sub_zero]
  ext n
  simp only [L,PowerSeries.coeff_mk]
  apply ways_stable n _ hs h
  · simp [hc.1]
  · funext r
    rw [canon_E (List.cons_ne_nil _ _) cc,canon_E hw hc,h]
  · simp [last_cons hw,hl,hh.ne']
  · simp [h]; omega

/-- At the last permitted ascent height a full pole can be reached by
prepending a maximum, then (if necessary) one more letter using all of i. -/
theorem exit_ready (hw : w ≠ []) (hc : Canon w) (hh : 0 < H w)
    (hs : H w + 1 + i ≤ w.length) : Ready (0 :: w) i 0 := by
  have hl : 0 < last (0 :: w) := by simp [last_cons hw]
  by_cases hi : i = 0
  · exact Or.inl ⟨hl,hi,rfl⟩
  let r := H w + 1 + i
  have hr : 0 < r := by unfold r; omega
  have he : E (0 :: w) r = H w + 1 := by
    rw [E,ite_eq_left hr,E_zero,canon_E hw hc]
    unfold r; omega
  have ha : H (r :: 0 :: w) = H w + 1 := by simp [H,inc,hr]
  refine Or.inr ⟨r,by simp; exact hs.trans (Nat.le_succ _),?_,?_,?_⟩
  · rw [di,he]; unfold r; omega
  · rw [dj,he,ha]; omega
  · rw [last_cons (List.cons_ne_nil _ _)]; omega

end
end DPS
