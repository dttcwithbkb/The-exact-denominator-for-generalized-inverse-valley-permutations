module

public import DPS.Expansion
public import DPS.Correction

@[expose] public section

namespace DPS
open List
variable {x y c d g : ℕ} {u v w : Word}

theorem G_append (w : Word) (y x : ℕ) :
    G (w ++ [y]) x = G w x + if x < y then 1 else 0 := by
  by_cases h : x < y <;> simp [G,filter_append,h]

/-- Appending a fresh actual value has exactly the stipulated corank
action. This directly links insertion to one-line notation. -/
theorem push_encode (hy : y ∉ w) :
    push (encode w) (G w y) = encode (w ++ [y]) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [mem_cons,not_or] at hy
    rw [encode,push,G_cons,cons_append,encode,G_append]
    have h : (G w y + (if y < x then 1 else 0) ≤ G w x) ↔ x < y := by
      by_cases he : x < y
      · have := G_anti w he.le
        split_ifs <;> omega
      · have := G_anti w (le_of_not_gt he)
        split_ifs <;> omega
    rw [bump,rest,if_congr h rfl rfl,if_congr h rfl rfl,← ih hy.2]
    split_ifs <;> first | omega | simp_all

theorem last_encode (hy : y ∉ w) : last (encode (w ++ [y])) = G w y := by
  rw [← push_encode hy]
  exact last_push (valid_encode w) (by rw [length_encode]; exact length_filter_le _ _)

theorem rises_encode (w : Word) (x y : ℕ) :
    rises (encode (w ++ [x,y])) = true ↔ x < y := by
  induction w with
  | nil =>
    simp [encode,rises,G]
  | cons c w ih =>
    rw [cons_append,encode,rises_cons (by simp),ih]

theorem down_encode (w : Word) (x y : ℕ) :
    first (encode (x :: y :: w)) ≤ first (encode (y :: w)) ↔ y ≤ x := by
  rw [encode,encode,first_cons,first_cons,G_cons]
  by_cases h : x < y
  · have := G_anti w h.le; split_ifs; omega
  · have := G_anti w (le_of_not_gt h); split_ifs; omega

theorem rank_encode (hy : y ∉ w) :
    rank (encode (w ++ [y])) = smaller w y := by
  have := G_compl hy
  rw [rank,length_encode,last_encode hy,length_append,length_cons,length_nil]
  omega

/-- Lemma 3.1, first assertion. In a suffix ending in an ascent,
any letter exceeding the final letter rules out a zero at its start.
This includes all starts weakly before the maximum of a prefix. -/
theorem before_maximum (hc : rises (encode (x :: w)) = true)
    (hs : x :: w = u ++ [y]) (hy : y ∉ u) (hm : ∃ a ∈ u, y < a) :
    ¬ (G w x = ext w x ∧ H (encode (x :: w)) = ext w x) := by
  intro hz
  have h : Canon (encode (x :: w)) := by
    rw [encode,canon_zero,ext_code]; rw [encode] at hz; exact hz
  have hl := good_record (w:=encode (x :: w)) ⟨h.1.ge,h.2⟩ hc
  rw [hs,last_encode hy] at hl
  obtain ⟨a,ha,he⟩ := hm
  have := G_strict ha he
  omega

def advance (g : ℕ) (l : Word) := l.foldl move g
def markedThrough (g : ℕ) : Word → Word → Prop
  | [], _ => True
  | a :: l, w => mark g (a :: (l ++ w)) ∧ markedThrough (move g a) l w

theorem height_flat {l : Word} (h : (c :: (l ++ [d])).Pairwise (· ≤ ·)) (w : Word) :
    H (c :: (l ++ d :: w)) = H (d :: w) := by
  induction l generalizing c with
  | nil =>
    have : c ≤ d := (pairwise_cons.mp h).1 d (by simp)
    simp [H,inc,this.not_gt]
  | cons b l ih =>
    have : c ≤ b := (pairwise_cons.mp h).1 b (by simp)
    rw [cons_append,H,inc,first_cons,ite_eq_right this.not_gt,Nat.add_zero]
    exact ih (pairwise_cons.mp h).2

/-- Interior positions are marked too. Pairwise nondecreasing coranks
encode a strictly decreasing run, by down_encode. -/
theorem mark_blocks {l : Word} (h : (c :: (l ++ [d])).Pairwise (· ≤ ·))
    (hm : mark g (c :: (l ++ d :: w))) (he : mark (advance g (c :: l)) (d :: w)) :
    markedThrough g (c :: l) (d :: w) := by
  induction l generalizing c g with
  | nil => exact ⟨hm,trivial⟩
  | cons b l ih =>
    rw [markedThrough]
    refine ⟨hm,ih (pairwise_cons.mp h).2 ?_ he⟩
    have h₁ : c = H (c :: ((b :: l) ++ d :: w)) := hm.2.2.1
    have h₂ : d = H (d :: w) := he.2.2.1
    have h₃ : c ≤ b := (pairwise_cons.mp h).1 b (by simp)
    have h₄ : b ≤ d := (pairwise_cons.mp (pairwise_cons.mp h).2).1 d (by simp)
    have h₅ : g ≤ c := hm.2.1
    rw [height_flat h] at h₁
    have hk := good_prev (mark_good hm)
    exact ⟨cons_ne_nil _ _,by rw [first_cons,move]; omega,
      by rw [first_cons,height_flat (pairwise_cons.mp h).2]; omega,hk.2⟩

end DPS
