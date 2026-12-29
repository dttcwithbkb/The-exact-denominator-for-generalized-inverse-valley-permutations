module

public import DPS.Marks

@[expose] public section

namespace DPS
variable {w v : Word} {g c : ℕ}

/-- We do not expand a zero corank. In a prefix ending in an ascent
every mark has positive corank. -/
def Slot (g : ℕ) (w : Word) := mark g w ∧ 0 < first w
instance (g : ℕ) (w : Word) : Decidable (Slot g w) := by unfold Slot; infer_instance
def Dup (g c : ℕ) (w : Word) := Slot g w ∧ c = first w
instance (g c : ℕ) (w : Word) : Decidable (Dup g c w) := by unfold Dup; infer_instance
def join (g c : ℕ) (w : Word) := if Dup g c w then w else c :: w
def shrink (g : ℕ) : Word → Word
  | [] => []
  | c :: w => join g c (shrink (move g c) w)
def Reduced (g : ℕ) : Word → Prop
  | [] => True
  | c :: w => ¬Dup g c w ∧ Reduced (move g c) w
def slots (g : ℕ) : Word → ℕ
  | [] => 0
  | c :: w => slots (move g c) w + if Slot g (c :: w) then 1 else 0

theorem dup_iff : Dup g c w ↔
    Slot g (c :: w) ∧ mark (move g c) w := by
  constructor
  · rintro ⟨⟨⟨hn,hg,hc⟩,hp⟩,rfl⟩
    have hh := hc.1
    have h : Canon (first w :: w) :=
      (canon_up hn hc hh.ge (by omega)).2.1
    exact ⟨⟨⟨List.cons_ne_nil _ _,hg,h⟩,hp⟩,hn,by unfold move; omega,hc⟩
  · rintro ⟨⟨hm,hp⟩,hn⟩
    cases w with
    | nil => exact (hn.1 rfl).elim
    | cons a w =>
      have e := mark_pair hm hn
      subst a
      exact ⟨⟨⟨hn.1,hm.2.1,hn.2.2⟩,hp⟩,rfl⟩

theorem first_join (g c : ℕ) (w : Word) : first (join g c w) = c := by
  unfold join; split
  next h => exact h.2.symm
  · rfl
theorem join_ne (g c : ℕ) (w : Word) : join g c w ≠ [] := by
  unfold join; split
  next h => exact h.1.1.1
  · simp

theorem shrink_reduced (g : ℕ) (w : Word) : Reduced g (shrink g w) := by
  induction w generalizing g with
  | nil => trivial
  | cons c w ih =>
    rw [shrink,join]
    split
    next h =>
      specialize ih (move g c)
      generalize shrink (move g c) w = v at *
      cases v with
      | nil => trivial
      | cons a v =>
        have eq : c = a := h.2
        subst a
        have hg : g ≤ c := h.1.1.2.1
        rw [Reduced] at ih ⊢
        rw [show move g c = c by unfold move; omega,show move c c = c by unfold move; omega] at ih
        rw [show move g c = c by unfold move; omega]
        refine ⟨fun d => ih.1 ?_,ih.2⟩
        exact ⟨⟨⟨d.1.1.1,d.2.le,d.1.1.2.2⟩,d.1.2⟩,d.2⟩
    next h => exact ⟨h,ih _⟩

theorem shrink_id (hr : Reduced g w) : shrink g w = w := by
  induction w generalizing g with
  | nil => rfl
  | cons c w ih =>
    rw [Reduced] at hr
    rw [shrink,ih hr.2,join,ite_eq_right hr.1]

structure Same (w v : Word) : Prop where
  hd : first w = first v
  height : H w = H v
  opt : E w = E v
  costI : I w = I v
  costJ : J w = J v
  len : min w.length 2 = min v.length 2
  up : rises w = rises v
  fin : rises w = true → last w = last v

theorem Same.trans {u : Word} (h : Same w v) (k : Same v u) : Same w u :=
  ⟨h.hd.trans k.hd,h.height.trans k.height,h.opt.trans k.opt,h.costI.trans k.costI,
   h.costJ.trans k.costJ,h.len.trans k.len,h.up.trans k.up,
   fun a => (h.fin a).trans (k.fin (h.up.symm.trans a))⟩

theorem Same.cons (h : Same w v) (c : ℕ) : Same (c :: w) (c :: v) := by
  have hh : H (c :: w) = H (c :: v) := by simp [H,inc,h.hd,h.height]
  have hl := h.len
  have he : rises (c :: w) = rises (c :: v) := by
    by_cases hw : 2 ≤ w.length
    · rw [rises_cons hw,rises_cons (by omega),h.up]
    match w,v with
    | [],[] | [_],[_] => rfl
    | [],_ :: _ | _ :: _,[] | _ :: _ :: _,_ | [_],_ :: _ :: _ =>
      simp only [List.length_cons,List.length_nil] at *; omega
  refine ⟨rfl,hh,by funext r; simp [E,h.opt],by simp [I,di,h.costI,h.opt],
    by simp [J,dj,h.costJ,h.opt,hh],by simp only [List.length_cons]; omega,he,?_⟩
  intro hu
  by_cases hw : 2 ≤ w.length
  · rw [rises_cons hw] at hu
    rw [last_cons (List.ne_nil_of_length_pos (by omega)),
        last_cons (List.ne_nil_of_length_pos (by omega)),h.fin hu]
  match w,v with
  | [],[] => rfl
  | [_],[_] => simp [last]
  | [],_ :: _ | _ :: _,[] | _ :: _ :: _,_ | [_],_ :: _ :: _ =>
    simp only [List.length_cons,List.length_nil] at *; omega

theorem dup_same (hd : Dup g c w) (hv : Valid w) : Same (c :: w) w := by
  obtain ⟨⟨⟨hn,_,hc⟩,hp⟩,rfl⟩ := hd
  have hh := hc.1
  obtain ⟨he,hk,ha,hb⟩ := canon_up hn hc hh.ge (by omega)
  have hl : 2 ≤ w.length := by
    cases w with
    | nil => contradiction
    | cons a w =>
      rw [Valid] at hv
      rw [first_cons] at hp
      rw [List.length_cons]; omega
  refine ⟨rfl,he.trans hh,?_,by simp [I,ha],by simp [J,hb],
    by rw [List.length_cons]; omega,rises_cons hl _,?_⟩
  · funext r
    rw [canon_E (List.cons_ne_nil _ _) hk,canon_E hn hc,he,hh]
  · intro hu
    rw [good_record ⟨hk.1.ge,hk.2⟩ hu,good_record ⟨hh.ge,hc.2⟩ ((rises_cons hl _).symm.trans hu)]

/-- Simultaneous contraction preserves all data used by any earlier
letter. The threshold ensures the contracted code stays admissible. -/
theorem shrink_spec (hv : Valid w) (hg : g ≤ w.length) :
    Valid (shrink g w) ∧ g ≤ (shrink g w).length ∧ Same w (shrink g w) := by
  induction w generalizing g with
  | nil =>
    exact ⟨hv,hg,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩⟩
  | cons c w ih =>
    rw [Valid] at hv
    rw [List.length_cons] at hg
    obtain ⟨ht,hl,hs⟩ := ih hv.2 (show move g c ≤ w.length by unfold move; omega)
    rw [shrink,join]
    unfold move at hl
    split
    next hd =>
      have h : g ≤ c := hd.1.1.2.1.trans hd.2.ge
      exact ⟨ht,by unfold move; omega,(hs.cons c).trans (dup_same hd ht)⟩
    next =>
      exact ⟨⟨by unfold move; omega,ht⟩,by rw [List.length_cons]; unfold move; omega,hs.cons c⟩

end DPS
