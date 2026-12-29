module

public import DPS.Small

@[expose] public section

namespace DPS
open Finset
variable {u v w : Word} {y d : ℕ}

/-- Count e of Lemma 2.2 directly on letters, with the old origin fixed. -/
def unchanged (y : ℕ) : Word → ℕ
  | [] => 0
  | x :: w => unchanged y w +
      if x < y ∧ ext (w ++ [y]) x = ext w x then 1 else 0

theorem missed_encode (hy : y ∉ w) :
    missed (encode w) (G w y) = unchanged y w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at hy
    rw [encode,G_cons,missed,unchanged]
    have hc : (G w y + (if y < x then 1 else 0) ≤ G w x) ↔ x < y := by
      by_cases he : x < y
      · have := G_anti w he.le
        split_ifs <;> omega
      · have := G_anti w (le_of_not_gt he)
        split_ifs <;> omega
    have hr : rest (G w y + if y < x then 1 else 0) (G w x) = G w y := by
      rw [rest,if_congr hc rfl rfl]
      split_ifs <;> omega
    have hb : bump (G w y + if y < x then 1 else 0) (G w x) = G (w ++ [y]) x := by
      rw [bump,if_congr hc rfl rfl,G_append]; split <;> omega
    rw [hr,hb,ih hy.2,push_encode hy.2,ext_code,ext_code]
    simp only [hc]

theorem step_bounds (hv : Valid w) (hd : d ≤ w.length) :
    I w + (if last w < d ∧ d < w.length then 1 else 0) ≤ I (push w d) ∧
    J w + (if 0 < d ∧ d ≤ last w then 1 else 0) ≤ J (push w d) := by
  obtain ⟨_,_,ha,hb⟩ := step_costs hv hd
  rcases lt_or_ge (last w) d with h|h
  · obtain ⟨_,_⟩ := ha h
    split_ifs <;> omega
  · have := hb h
    split_ifs <;> omega

/-- The counters record paid descents and nonrecord ascents, respectively. -/
inductive History : Word → ℕ → ℕ → Prop where
  | start : History [0] 0 0
  | step {w : Word} {a b d : ℕ} (h : History w a b) (hd : d ≤ w.length) :
    History (push w d) (a + if last w < d ∧ d < w.length then 1 else 0)
      (b + if 0 < d ∧ d ≤ last w then 1 else 0)

theorem history_exists (hv : Valid w) (hn : w ≠ []) : ∃ a b, History w a b := by
  suffices ∀ n w, w ∈ codes (n+1) → ∃ a b, History w a b by
    have hpos := List.length_pos_iff.mpr hn
    exact this (w.length-1) w (mem_codes.mpr ⟨by omega,hv⟩)
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [show codes 1 = {[0]} by decide,mem_singleton] at hw
    exact ⟨0,0,hw.symm ▸ History.start⟩
  | succ n ih =>
    intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    obtain ⟨u,hu,hl',h⟩ := push_onto hv hn
    obtain ⟨a,b,hs⟩ := ih u (mem_codes.mpr ⟨by omega,hu⟩)
    have := last_lt w hn
    have e := hs.step (d:=last w) (by omega)
    rw [h] at e
    exact ⟨_,_,e⟩

theorem history_bounds {a b : ℕ} (h : History w a b) :
    Valid w ∧ a ≤ I w ∧ b ≤ J w := by
  induction h with
  | start => exact ⟨⟨le_rfl,trivial⟩,Nat.zero_le _,Nat.zero_le _⟩
  | step _ hd ih =>
    have := step_bounds ih.1 hd
    exact ⟨valid_push ih.1 hd,by omega,by omega⟩

/-- The first zero digit is the maximum. This bound applies to its
position and hence to every record in a prefix with a final U step. -/
theorem record_bound (u : Word) (hv : v ≠ []) (hr : rises (u ++ 0 :: v) = true) :
    u.length+1 ≤ I (u ++ 0 :: v) + J (u ++ 0 :: v) := by
  have hl (l : Word) : 0 < last (l ++ 0 :: v) := by
    induction l with
    | nil => simp [last_cons hv]
    | cons c l ih =>
      rw [List.cons_append,last_cons (by simp)]
      omega
  induction u with
  | nil =>
    have hh := rise_height hr
    simp only [List.nil_append,List.length_nil,J,dj,E_zero,Nat.sub_zero] at *
    omega
  | cons c u ih =>
    rw [List.cons_append,rises_cons (by simp; have := List.length_pos_iff.mpr hv; omega)] at hr
    have hb : ¬ Good (u ++ 0 :: v) := fun h => (hl u).ne' (good_record h hr)
    have := bad_cost hb c
    specialize ih hr
    rw [List.length_cons,List.cons_append,I,J]
    omega

/-- At length three the only member has one-line notation 132. -/
theorem only_132 (p : Perm 3) :
    raj (word p) - inv (word p) = 1 ∧ raj (word p) - maj (word p) = 0 ↔
    word p = [0,2,1] := by
  let q : Perm 3 := Equiv.swap 1 2
  have e : word q = [0,2,1] := by decide +revert
  let s := (univ : Finset (Perm 3)).filter fun t =>
    raj (word t) - inv (word t) = 1 ∧ raj (word t) - maj (word t) = 0
  have hc : s.card = 1 := by simpa [v,s] using v10_coeff 0
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have hm (t : Perm 3) : t ∈ s ↔
      raj (word t) - inv (word t) = 1 ∧ raj (word t) - maj (word t) = 0 := by simp [s]
  have hq : q ∈ s := by rw [hm,e]; decide
  rw [hx,mem_singleton] at hq
  subst x
  constructor
  · intro h
    rw [← hm,hx,mem_singleton] at h
    rw [h,e]
  · intro h; rw [h]; decide

end DPS
