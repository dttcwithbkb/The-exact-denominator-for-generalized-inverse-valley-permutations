module

public import DPS.Statistics

@[expose] public section

namespace DPS
open List

def larger (x : ℕ) (w : Word) := w.filter (fun a => x < a)
def tops : ℕ → Word → Word
  | _, [] => []
  | x, y :: w => if x < y then y :: tops y w else tops y w

theorem tops_length (x : ℕ) (w : Word) : (tops x w).length = H (encode (x :: w)) := by
  cases w with
  | nil => rfl
  | cons y w => rw [tops,H_code,← tops_length y w]; split <;> simp

theorem ext_eq_G (w : Word) (x : ℕ) :
    ext w x = G w x ↔ (larger x w).Pairwise (· < ·) := by
  obtain ⟨⟨v,⟨hs,hp⟩,hl⟩,hb⟩ := ext_max w x
  have ha : v <+ larger x w :=
    sublist_filter_iff.mpr ⟨v,hs,(filter_eq_self.mpr
      (fun y hy => decide_eq_true ((pairwise_cons.mp hp).1 y hy))).symm⟩
  constructor
  · intro he
    rw [← ha.eq_of_length (hl.trans he)]
    exact (pairwise_cons.mp hp).2
  · intro h
    have hg := hb (larger x w) ⟨filter_sublist,pairwise_cons.mpr
      ⟨fun y hy => of_decide_eq_true (mem_filter.mp hy).2,h⟩⟩
    exact le_antisymm (hl ▸ ha.length_le : ext w x ≤ (larger x w).length) hg

theorem larger_sub_tops {x p : ℕ} {w : Word}
    (h : (larger x (p :: w)).Pairwise (· < ·)) :
    larger x w <+ tops p w := by
  induction w generalizing p with
  | nil => exact Sublist.refl _
  | cons y w ih =>
    have h' : (larger x (y :: w)).Pairwise (· < ·) := h.sublist
      ((show y :: w <+ p :: y :: w from sublist_cons_of_sublist _ (Sublist.refl _)).filter _)
    specialize ih h'
    rw [tops]
    by_cases hy : x < y
    · have hp : p < y := by
        by_cases hx : x < p
        · simp [larger,hx,hy] at h
          exact h.1.1
        · omega
      rw [ite_eq_left hp]
      simpa [larger,filter_cons,hy] using ih.cons_cons y
    · have e : larger x (y :: w) = larger x w := by simp [larger,hy]
      rw [e]; split
      · exact ih.cons y
      · exact ih

/-- Lemma 2.1. Lists of values identify the positions because a permutation
has no repeats. No assumption of a zero contribution is implicit. -/
theorem zero_iff (x : ℕ) (w : Word) :
    (G w x = ext w x ∧ H (encode (x :: w)) = ext w x) ↔
    larger x w = tops x w ∧ (larger x w).Pairwise (· < ·) := by
  rw [← tops_length]
  constructor
  · rintro ⟨hg,hh⟩
    have hs := (ext_eq_G w x).mp hg.symm
    exact ⟨(larger_sub_tops (x:=x) (p:=x) (w:=w)
      (by simpa [larger,filter_cons] using hs)).eq_of_length (hg.trans hh.symm),hs⟩
  · rintro ⟨he,hp⟩
    have h := ((ext_eq_G w x).mpr hp).symm
    rw [← he]
    exact ⟨h,h⟩

/-- The first entry of a forbidden triple is the starting value x. -/
def Avoid132 : Word → Prop
  | [] => True
  | x :: w => (larger x w).Pairwise (· < ·) ∧ Avoid132 w

theorem avoids_iff (w : Word) : I (encode w) = 0 ↔ Avoid132 w := by
  induction w with
  | nil => simp [I,encode,Avoid132]
  | cons x w ih =>
    have h := E_le (encode w) (G w x)
    rw [ext_code] at h
    rw [encode,I,di,ext_code,Avoid132,← ext_eq_G,Nat.add_eq_zero_iff,ih]
    grind

theorem raj_eq_inv_iff {w : Word} (hw : w.Nodup) : raj w = inv w ↔ Avoid132 w := by
  rw [← avoids_iff]
  have := defect_sum hw
  omega
end DPS
