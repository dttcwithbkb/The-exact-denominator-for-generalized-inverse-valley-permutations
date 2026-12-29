module

public import DPS.Code

@[expose] public section

namespace DPS
open Finset
variable {w : Word} {c d n : ℕ}

/-- Right insertion with d old letters above the inserted one. -/
def bump (d c : ℕ) := if d ≤ c then c+1 else c
def rest (d c : ℕ) := if d ≤ c then d else d-1
def push : Word → ℕ → Word
  | [], _ => [0]
  | c :: w, d => bump d c :: push w (rest d c)

@[simp] theorem length_push (w : Word) (d : ℕ) : (push w d).length = w.length + 1 := by
  induction w generalizing d <;> simp_all [push]

@[simp] theorem push_ne (w : Word) (d : ℕ) : push w d ≠ [] :=
  List.ne_nil_of_length_pos (by simp)

theorem rest_le (hc : c ≤ w.length) (hd : d ≤ (c :: w).length) : rest d c ≤ w.length := by
  simp only [List.length_cons] at hd
  unfold rest; split <;> omega

theorem valid_push (hw : Valid w) (hd : d ≤ w.length) : Valid (push w d) := by
  induction w generalizing d with
  | nil => simp [push,Valid]
  | cons c w ih =>
    rw [Valid] at hw
    rw [push, Valid, length_push]
    exact ⟨by unfold bump; split <;> omega, ih hw.2 (rest_le hw.1 hd)⟩

theorem last_push (hv : Valid w) (hd : d ≤ w.length) : last (push w d) = d := by
  induction w generalizing d with
  | nil => simp at hd; simp [push,last,hd]
  | cons c w ih =>
    rw [push, last_cons (push_ne _ _), ih hv.2 (rest_le hv.1 hd)]
    unfold bump rest; split_ifs <;> omega

def pop : Word → Word
  | [] | [_] => []
  | a :: b :: w =>
    (if last (a :: b :: w) < a then a-1 else a) :: pop (b :: w)

theorem pop_cons (hw : w ≠ []) :
    pop (c :: w) = (if last (c :: w) < c then c-1 else c) :: pop w := by
  cases w <;> trivial

theorem pop_push (hv : Valid w) (hd : d ≤ w.length) : pop (push w d) = w := by
  induction w generalizing d with
  | nil => rfl
  | cons c w ih =>
    have hh := last_push hv hd
    rw [push] at hh ⊢
    rw [pop_cons (push_ne _ _), hh, ih hv.2 (rest_le hv.1 hd)]
    congr 1
    unfold bump; split_ifs <;> omega

theorem push_onto (hw : Valid w) (hne : w ≠ []) :
    ∃ u, Valid u ∧ u.length + 1 = w.length ∧ push u (last w) = w := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    rw [Valid] at hw
    by_cases h : w = []
    · subst w; simp at hw
      exact ⟨[],trivial,rfl,by simp [hw.1,push]⟩
    obtain ⟨u,hu,hl,he⟩ := ih hw.2 h
    have := last_lt w h
    by_cases hc : c ≤ last w
    · refine ⟨c :: u, ⟨by omega, hu⟩, by simp [hl], ?_⟩
      rw [push,last_cons h,ite_eq_left hc]
      simp [bump, rest, show ¬ last w + 1 ≤ c by omega, he]
    · refine ⟨(c-1) :: u, ⟨by omega, hu⟩, by simp [hl], ?_⟩
      rw [push,last_cons h,ite_eq_right hc]
      simp [bump, rest, show last w ≤ c-1 by omega, he, Nat.sub_add_cancel (show 1 ≤ c by omega)]

theorem sum_push {R : Type} [AddCommMonoid R] (n : ℕ) (g : Word → R) :
    ∑ w ∈ codes (n+1), g w = ∑ d ∈ range (n+1), ∑ w ∈ codes n, g (push w d) := by
  rw [← sum_product (f := fun p : ℕ × Word => g (push p.2 p.1))]
  symm
  apply sum_bij' (fun p _ => push p.2 p.1) (fun w _ => (last w,pop w))
  · rintro ⟨d,w⟩ hp
    simp only [mem_product, mem_range, mem_codes] at hp
    exact mem_codes.mpr ⟨by simp [hp.2.1], valid_push (w:=w) (d:=d) hp.2.2 (by omega)⟩
  · intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    obtain ⟨u,hu,h,e⟩ := push_onto hv hn
    have hd := last_lt w hn
    have hp := pop_push hu (show last w ≤ u.length by omega)
    rw [e] at hp
    simp only [mem_product, mem_range, mem_codes, hp]
    exact ⟨by omega, by omega, hu⟩
  · rintro ⟨d,w⟩ hp
    simp only [mem_product, mem_range, mem_codes] at hp
    have h : d ≤ w.length := by omega
    exact Prod.ext (last_push hp.2.2 h) (pop_push hp.2.2 h)
  · intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    obtain ⟨u,hu,h,e⟩ := push_onto hv hn
    have hd := last_lt w hn
    have hp := pop_push hu (show last w ≤ u.length by omega)
    rw [e] at hp
    simp only [hp,e]
  · intros; rfl

theorem step_cmp (hw : w ≠ []) (c d : ℕ) :
    (rest d c ≤ last w ↔ d ≤ last (c :: w)) := by
  rw [last_cons hw]
  unfold rest; split_ifs <;> omega

theorem rises_push (hw : w ≠ []) (hv : Valid w) (hd : d ≤ w.length) :
    rises (push w d) = true ↔ d ≤ last w := by
  induction w generalizing d with
  | nil => contradiction
  | cons c w ih =>
    rw [Valid] at hv
    by_cases h : w = []
    · subst w
      simp at hv hd
      simp [hv.1,push,rises,bump,last]
      split <;> simp_all
    rw [push,rises_cons (by rw [length_push]; have := List.length_pos_iff.mpr h; omega),
      ih h hv.2 (rest_le hv.1 hd),step_cmp h]

theorem H_push (hw : w ≠ []) (hv : Valid w) (hd : d ≤ w.length) :
    H (push w d) = H w + if d ≤ last w then 1 else 0 := by
  induction w generalizing d with
  | nil => contradiction
  | cons c w ih =>
    rw [Valid] at hv
    by_cases h : w = []
    · subst w; simp at hv hd
      simp [hv.1,push,H,inc,first,bump,last]
      split <;> simp_all
    rw [push,H,H,ih h hv.2 (rest_le hv.1 hd),if_congr (step_cmp h c d) rfl rfl]
    cases w with
    | nil => contradiction
    | cons b w =>
      simp only [inc,push,first_cons,bump,rest]
      grind

end DPS
