module

public import DPS.Shrink

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w u v : Word} {g c n : ℕ}

theorem shrink_length (w : Word) (g : ℕ) : (shrink g w).length ≤ w.length := by
  induction w generalizing g with
  | nil => exact le_rfl
  | cons c w ih =>
    specialize ih (move g c)
    rw [shrink,join,List.length_cons]; split <;> (try rw [List.length_cons]) <;> omega

theorem join_fiber (hr : Reduced g (c :: v)) :
    join g c w = c :: v ↔ w = v ∨ Slot g (c :: v) ∧ w = c :: v := by
  rw [Reduced] at hr
  unfold join
  split
  next h =>
    constructor
    · rintro rfl; exact Or.inr ⟨h.1,rfl⟩
    · rintro (rfl|⟨_,e⟩)
      · exact (hr.1 h).elim
      · exact e
  next h =>
    simp only [List.cons.injEq,true_and]
    constructor
    · exact Or.inl
    · rintro (e|⟨s,rfl⟩)
      · exact e
      · exact (h ⟨s,rfl⟩).elim

theorem shrink_threshold (h : Slot g (c :: w)) (u : Word) :
    shrink (move g c) u = c :: w ↔ shrink g u = c :: w := by
  cases u with
  | nil => simp [shrink]
  | cons a u =>
    by_cases he : a = c
    · subst a
      have hg : g ≤ c := h.1.2.1
      rw [shrink,shrink,show move g c = c by unfold move; omega,
          show move c c = c by unfold move; omega]
      have eq (v : Word) : Dup c c v ↔ Dup g c v := by
        simp only [Dup,Slot,mark]
        grind
      simp only [join,eq]
    · have hn (d : ℕ) : shrink d (a :: u) ≠ c :: w := by
        intro ha
        apply he
        simpa [shrink,first_join] using congrArg first ha
      simp [hn]

def indicator (g : ℕ) (v u : Word) : ℤ := if shrink g u = v then 1 else 0
def fiber (g : ℕ) (v : Word) : S :=
  PowerSeries.mk fun n => ∑ u ∈ codes n, indicator g v u

theorem fiber_step (hr : Reduced g (c :: v)) (hv : Valid (c :: v)) (_hg : g ≤ (c :: v).length)
    (n : ℕ) :
    ∑ u ∈ codes (n+1), indicator g (c :: v) u =
      ∑ u ∈ codes n, indicator (move g c) v u +
      (if Slot g (c :: v) then ∑ u ∈ codes n, indicator g (c :: v) u else 0) := by
  rw [sum_codes,sum_comm]
  have h (w : Word) (hw : w ∈ codes n) : (∑ a ∈ range (n+1), indicator g (c :: v) (a :: w)) =
      indicator (move g c) v w + (if Slot g (c :: v) then indicator g (c :: v) w else 0)
      := by
    by_cases hc : c ≤ n
    · rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))]
      · unfold indicator
        simp only [shrink,join_fiber hr]
        by_cases hs : Slot g (c :: v)
        · simp only [shrink_threshold hs w]
          have ne : v ≠ c :: v := by intro e; have := congrArg List.length e; simp at this
          have eq := shrink_threshold hs w
          split_ifs <;> grind
        · simp [hs]
      · intro b _ hb
        unfold indicator
        apply ite_eq_right
        intro he
        exact hb (by simpa [shrink,first_join] using congrArg first he)
    · have hm : n < c := by omega
      have hd := shrink_length w (move g c)
      have hd' := shrink_length w g
      have hl := (mem_codes.mp hw).1
      have hcv : c ≤ v.length := hv.1
      have ne : shrink (move g c) w ≠ v := by intro e; rw [e] at hd; omega
      have ne' : shrink g w ≠ c :: v := by intro e; rw [e,List.length_cons] at hd'; omega
      simp only [indicator,ne,ne',↓reduceIte,ite_self,add_zero]
      apply sum_eq_zero
      intro b hb
      rw [mem_range] at hb
      apply ite_eq_right
      intro he
      have : b = c := by simpa [shrink,first_join] using congrArg first he
      omega
  rw [sum_congr rfl h]
  rw [sum_add_distrib,sum_ite_irrel,sum_const_zero]


theorem fiber_eq (hr : Reduced g (c :: v)) (hv : Valid (c :: v)) (hg : g ≤ (c :: v).length) :
    fiber g (c :: v) = X * (fiber (move g c) v +
      if Slot g (c :: v) then fiber g (c :: v) else 0) := by
  ext n
  cases n with
  | zero => simp [fiber,indicator,codes,shrink,X]
  | succ n =>
    rw [X,PowerSeries.coeff_succ_X_mul,map_add,apply_ite (PowerSeries.coeff n)]
    simp only [fiber,PowerSeries.coeff_mk,map_zero]
    exact fiber_step hr hv hg n

/-- The bivariate bookkeeping in Lemma 3.2, coefficient by coefficient.
For each mark there is one free nonnegative extra length. -/
theorem fiber_series (hr : Reduced g v) (hv : Valid v) (hg : g ≤ v.length) :
    B ^ slots g v * fiber g v = X ^ v.length := by
  induction v generalizing g with
  | nil =>
    rw [slots,pow_zero,one_mul,List.length_nil,pow_zero]
    ext n
    rw [fiber,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    cases n with
    | zero => rw [codes,sum_singleton]; simp [indicator,shrink]
    | succ n =>
      rw [sum_codes,ite_eq_right (Nat.succ_ne_zero _)]
      simp [indicator,shrink,join_ne]
  | cons c v ih =>
    have hc := fiber_eq hr hv hg
    rw [Valid] at hv
    rw [Reduced] at hr
    rw [List.length_cons] at hg
    have ht := ih hr.2 hv.2 (show move g c ≤ v.length by unfold move; omega)
    rw [slots,List.length_cons,pow_succ',← ht]
    split
    next h =>
      rw [ite_eq_left h,mul_add] at hc
      have eq : B * fiber g (c :: v) = X * fiber (move g c) v := by
        rw [B,sub_mul,one_mul]
        exact sub_eq_iff_eq_add.mpr hc
      rw [pow_succ,mul_assoc,eq,mul_left_comm]
    next h =>
      rw [ite_eq_right h,add_zero] at hc
      rw [Nat.add_zero,hc,mul_left_comm]

/-- In a nontrivial reduced prefix all marks are isolated. -/
theorem core_stats {w : Word} {g : ℕ} (hv : Valid w) (hr : Reduced g w) (hu : rises w = true) :
    slots g w = runs g w ∧ w.length = unmarked g w + slots g w := by
  match w with
  | [] | [_] => simp [rises] at hu
  | [c,b] =>
    have hb : b ≤ 0 := hv.2.1
    have hh := rise_height hu
    simp [rises] at hu
    have h : ¬mark (move g c) [b] := by
      intro hm
      have : move g c ≤ b := hm.2.1
      unfold move at this; omega
    simp only [runs,unmarked,slots,Slot,h,first_cons,List.length_cons,List.length_nil]
    split_ifs <;> grind
  | c :: a :: b :: v =>
    have ih := core_stats (g:=move g c) (w:=a :: b :: v) hv.2 hr.2 hu
    have hx : mark g (c :: a :: b :: v) → 0 < c := by
      intro h
      have e : c = H (c :: a :: b :: v) := h.2.2.1
      exact (rise_height hu).trans_eq e.symm
    have hn := hr.1
    rw [dup_iff,Slot,first_cons] at hn
    rw [slots,runs,unmarked,List.length_cons]; simp only [Slot,first_cons]
    split_ifs <;> grind

theorem core_bound (hv : Valid w) (hr : Reduced 0 w) (hu : rises w = true)
    (hl : 0 < last w) :
    slots 0 w ≤ J w ∧ w.length - slots 0 w ≤ 2*I w + 2*J w ∧ w.length ≤ 2*I w + 3*J w := by
  have := core_stats hv hr hu
  have := prefix_marks hv hu hl
  omega

end
end DPS
