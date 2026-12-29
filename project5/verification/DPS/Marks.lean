module

public import DPS.Zero
public import DPS.Terminal

@[expose] public section

namespace DPS
variable {w : Word} {g a c : ℕ}

/-- g is the largest count of remaining larger letters among earlier
origins. Moving across corank c updates g to max(c,g-1). -/
def move (g c : ℕ) := max c (g-1)
def mark (g : ℕ) (w : Word) := w ≠ [] ∧ g ≤ first w ∧ Canon w
instance (g : ℕ) (w : Word) : Decidable (mark g w) := by
  unfold mark Canon; infer_instance

def threshold (l w : Word) (g : ℕ) : Prop :=
  (∀ x ∈ l, G w x ≤ g) ∧ (g = 0 ∨ ∃ x ∈ l, G w x = g)

theorem threshold_nil (w : Word) : threshold [] w 0 := by simp [threshold]

theorem threshold_step {l : Word} {x : ℕ} (h : threshold l (x :: w) g) :
    threshold (x :: l) w (move g (G w x)) := by
  obtain ⟨ha,hb⟩ := h
  unfold threshold move
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_max_left _ _
    have := ha y hy
    rw [G_cons] at this
    by_cases hh : y < x
    · rw [ite_eq_left hh] at this; omega
    · have := G_anti w (le_of_not_gt hh); omega
  · right
    by_cases hx : g-1 ≤ G w x
    · exact ⟨x,List.mem_cons_self,(max_eq_left hx).symm⟩
    rcases hb with hz | ⟨y,hy,he⟩
    · omega
    rw [G_cons] at he
    refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
    by_cases hh : y < x
    · rw [ite_eq_left hh] at he; omega
    · have := G_anti w (le_of_not_gt hh)
      rw [ite_eq_right hh] at he; omega

theorem canon_zero (c : ℕ) (w : Word) :
    Canon (c :: w) ↔ c = E w c ∧ H (c :: w) = E w c := by
  unfold Canon; rw [first_cons]
  constructor
  · rintro ⟨he,ht⟩
    rw [← he,E,ite_eq_right (by omega)] at ht
    omega
  · rintro ⟨he,ht⟩
    have e : H (c :: w) = c := ht.trans he.symm
    rw [e,E,ite_eq_right (by omega)]
    exact ⟨rfl,he.symm⟩

theorem mark_spec {l : Word} {x : ℕ} (h : threshold l (x :: w) g) (hx : x ∉ l) :
    mark g (encode (x :: w)) ↔
      (∀ y ∈ l, x < y) ∧ G w x = ext w x ∧ H (encode (x :: w)) = ext w x := by
  rw [encode,mark,canon_zero,first_cons,ext_code]
  have e : g ≤ G w x ↔ ∀ y ∈ l, x < y := by
    constructor
    · intro hg y hy
      have ha := h.1 y hy
      have hn : y ≠ x := by rintro rfl; contradiction
      by_contra! hle
      have := G_anti w hle
      rw [G_cons,ite_eq_left (by omega)] at ha; omega
    · intro hl
      rcases h.2 with hz|⟨y,hy,he⟩
      · omega
      have := G_anti w (hl y hy).le
      rw [G_cons,ite_eq_right (hl y hy).not_gt] at he; omega
  simp [e]

/-- q is the ascent count of the longest suffix in Good. -/
def q : Word → ℕ
  | [] => 0
  | c :: w => if H (c :: w) ≤ c ∧ E (c :: w) (H (c :: w)) = H (c :: w)
    then H (c :: w) else q w

theorem q_good (hg : Good w) : q w = H w := by
  cases w with
  | nil => rfl
  | cons c w => unfold Good at hg; rw [first_cons] at hg; rw [q,ite_eq_left hg]
theorem q_bad (hb : ¬ Good (c :: w)) : q (c :: w) = q w := by
  unfold Good at hb; rw [first_cons] at hb; rw [q,ite_eq_right hb]

theorem rise_height {w : Word} (hu : rises w = true) : 0 < H w := by
  match w with
  | [] | [_] => simp [rises] at hu
  | [c,b] =>
    simp [rises] at hu
    simp only [H,inc,first_cons,show first [] = 0 by rfl]; grind
  | c :: a :: b :: v =>
    have hh := rise_height (w:=a :: b :: v) hu
    exact hh.trans_le (h_bounds _ _).1

theorem good_record {w : Word} (hg : Good w) (hu : rises w = true) : last w = 0 := by
  match w with
  | [] | [_] => simp [rises] at hu
  | [c,b] =>
    simp [rises] at hu
    simp [last,hu.ne']
  | c :: a :: b :: v =>
    have hh := rise_height hu
    have hc : H (c :: a :: b :: v) ≤ c := hg.1
    rw [last_cons (List.cons_ne_nil _ _),good_record (good_prev hg) hu,ite_eq_right (by omega)]

theorem q_le {w : Word} (hu : rises w = true) (hl : 0 < last w) : q w ≤ J w := by
  match w with
  | [] | [_] => simp [rises] at hu
  | [c,b] =>
    simp [rises] at hu
    simp [last,hu.ne'] at hl
  | c :: a :: b :: v =>
    have hb : ¬Good (c :: a :: b :: v) := fun h => hl.ne' (good_record h hu)
    rw [q_bad hb,J]
    by_cases h : 0 < last (a :: b :: v)
    · exact (q_le (w:=a :: b :: v) hu h).trans (Nat.le_add_right _ _)
    · have ec : c = 0 := by
        rw [last_cons (List.cons_ne_nil _ _)] at hl
        split at hl <;> omega
      subst c
      simp only [dj,E_zero,Nat.sub_zero]
      have hq (w : Word) : q w ≤ H w := by
        induction w with
        | nil => exact le_rfl
        | cons c w ih => rw [q]; have := h_bounds w c; split <;> omega
      exact (hq _).trans ((h_bounds _ _).1.trans (Nat.le_add_left _ _))


theorem mark_good (hm : mark g w) : Good w := ⟨hm.2.2.1.ge,hm.2.2.2⟩

theorem q_inc (w : Word) (c : ℕ) : q w ≤ q (c :: w) := by
  by_cases h : Good (c :: w)
  · rw [q_good h,q_good (good_prev h)]; exact (h_bounds _ _).1
  · rw [q_bad h]

theorem mark_pair (h : mark g (c :: a :: w)) (k : mark (move g c) (a :: w)) :
    c = a := by
  have hc : c = H (c :: a :: w) := h.2.2.1
  have ha : a = H (a :: w) := k.2.2.1
  have hb : move g c ≤ a := k.2.1
  rw [H,inc,first_cons] at hc
  unfold move at hb
  split at hc <;> omega

def runs (g : ℕ) : Word → ℕ
  | [] => 0
  | c :: w => runs (move g c) w + if mark g (c :: w) ∧ ¬mark (move g c) w then 1 else 0

def unmarked (g : ℕ) : Word → ℕ
  | [] => 0
  | c :: w => unmarked (move g c) w + if mark g (c :: w) then 0 else 1

/-- The stronger strict bound handles an unmarked gap after a mark.
If the next corank is above the current height without an intervening
ascent, it cannot fall back to the height within the same decreasing run. -/
theorem run_bound {w : Word} (hu : rises w = true) (hv : Valid w) (g : ℕ) :
    runs g w ≤ q w ∧ (Good w → H w < first w → runs g w < q w) := by
  match w with
  | [] | [_] => simp [rises] at hu
  | [c,b] =>
    have hh := rise_height hu
    simp [rises] at hu
    have hx : ¬ mark (move g c) [b] := by
      intro h
      have ha : move g c ≤ b := h.2.1
      have hb : b = H [b] := h.2.2.1
      unfold move at ha
      simp [H,inc,first] at hb
      have : b ≤ 0 := hv.2.1
      omega
    rw [runs,runs,runs,ite_eq_right (by tauto)]
    split
    next hm =>
      have he := hm.1.2.2.1
      rw [q_good (mark_good hm.1)]; omega
    next =>
      simp only [zero_add,zero_le,true_and]
      intro hg _
      rw [q_good hg]; exact hh
  | c :: a :: b :: v =>
    have h := run_bound (w:=a :: b :: v) hu hv.2 (move g c)
    have := q_inc (a :: b :: v) c
    rw [runs]
    by_cases hg : Good (c :: a :: b :: v)
    · have ht := good_prev hg
      have ha : H (a :: b :: v) ≤ a := ht.1
      rw [q_good hg]
      rw [q_good ht,first_cons] at h
      rw [first_cons,H,inc,first_cons]
      have hc : H (c :: a :: b :: v) ≤ c := hg.1
      rw [H,inc,first_cons] at hc
      split
      next hm =>
        have he : c = H (c :: a :: b :: v) := hm.1.2.2.1
        have hb : g ≤ c := hm.1.2.1
        rw [H,inc,first_cons] at he
        by_cases hs : a < c
        · simp [hs] at he ⊢; omega
        · rw [ite_eq_right hs] at he ⊢
          have hl : H (a :: b :: v) < a := by
            by_contra! hle
            exact hm.2 ⟨List.cons_ne_nil _ _,by rw [first_cons,move]; omega,
              by rw [first_cons]; omega,ht.2⟩
          have := h.2 ht hl
          omega
      next =>
        by_cases hs : a < c
        · rw [ite_eq_left hs]; omega
        · rw [ite_eq_right hs]; have := h.2 ht; omega
    · rw [ite_eq_right (fun h => hg (mark_good h.1))]
      exact ⟨by omega,fun h => (hg h).elim⟩

theorem unmarked_bound (w : Word) (g : ℕ) :
    unmarked g w ≤ 2*I w + J w + H w + (g-H w) := by
  induction w generalizing g with
  | nil => simp [unmarked]
  | cons c w ih =>
    specialize ih (move g c)
    have h := balance w c
    have hh := h_bounds w c
    rw [unmarked,I,J]
    unfold move at ih ⊢
    by_cases hg : Good (c :: w)
    · have := hg.1
      split
      · omega
      next hn =>
        have paid : 0 < di w c + dj w c ∨ H (c :: w) < g := by
          by_contra! he
          apply hn
          exact ⟨List.cons_ne_nil _ _,by rw [first_cons]; omega,
            (canon_zero ..).mpr (by omega)⟩
        omega
    · have hp : 0 < di w c + dj w c := by
        by_contra! he
        have hc := (canon_zero c w).mpr (by omega)
        exact hg ⟨hc.1.ge,hc.2⟩
      split <;> omega


theorem unmarked_prefix (hu : rises w = true) (hl : 0 < last w) (g : ℕ) :
    unmarked g w ≤ 2*I w + 2*J w + (g-H w-1) := by
  induction w generalizing g with
  | nil => simp [last] at hl
  | cons c w ih =>
    have hn : w ≠ [] := by rintro rfl; simp [rises] at hu
    have ht : rises w = true := by
      match w with
      | [] => contradiction
      | [b] =>
        simp [rises] at hu
        simp [last,hu.ne'] at hl
      | _ :: _ :: _ => exact hu
    have h := balance w c
    have hh := h_bounds w c
    have hp : 0 < di w c + dj w c := by
      by_contra! he
      have hc := (canon_zero c w).mpr (by omega)
      exact hl.ne' (good_record ⟨hc.1.ge,hc.2⟩ hu)
    rw [unmarked,I,J]
    by_cases hq : 0 < last w
    · specialize ih ht hq (move g c)
      unfold move at ih ⊢
      split <;> omega
    · have ec : c = 0 := by
        rw [last_cons hn] at hl
        split at hl <;> omega
      subst c
      have := unmarked_bound w (move g 0)
      unfold move at this ⊢
      split <;> omega

theorem prefix_marks (hv : Valid w) (hu : rises w = true) (hl : 0 < last w) :
    runs 0 w ≤ J w ∧ unmarked 0 w ≤ 2*I w + 2*J w := by
  have := q_le hu hl
  have := (run_bound hu hv 0).1
  have := unmarked_prefix hu hl 0
  omega

end DPS
