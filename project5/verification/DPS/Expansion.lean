module

public import DPS.CoreSeries

@[expose] public section

namespace DPS
variable {u v z y : Word} {g c k : ℕ}

/-- One nonnegative extra length for each mark, in position order.
Repeating the same corank inserts consecutive decreasing values. -/
def expand (g : ℕ) : Word → Word → Word
  | [], _ => []
  | c :: v, z =>
    if Slot g (c :: v) then List.replicate (z.headD 0) c ++
      c :: expand (move g c) v z.tail
    else c :: expand (move g c) v z

theorem expand_len (v : Word) (hz : z.length = slots g v) :
    (expand g v z).length = v.length + z.sum := by
  induction v generalizing g z with
  | nil =>
    rw [slots] at hz
    rw [List.eq_nil_of_length_eq_zero hz]; rfl
  | cons c v ih =>
    rw [slots] at hz
    rw [expand]
    split
    next hs =>
      rw [ite_eq_left hs] at hz
      cases z with
      | nil => simp at hz
      | cons k z =>
        simp at hz
        simp [ih hz]; omega
    next hs =>
      rw [ite_eq_right hs,Nat.add_zero] at hz
      rw [List.length_cons,ih hz,List.length_cons]; omega

theorem expand_repeat (hs : Slot g (c :: v)) (k : ℕ) (z : Word) :
    expand g (c :: v) (k :: z) = List.replicate k c ++ c :: expand (move g c) v z := by
  rw [expand,ite_eq_left hs]; rfl

theorem shrink_many (hs : Slot g (c :: v)) (hu : shrink g u = c :: v) (k : ℕ) :
    shrink g (List.replicate k c ++ u) = c :: v := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,shrink,(shrink_threshold hs _).mpr ih,
      join,ite_eq_left (show Dup g c (c :: v) from ⟨hs,rfl⟩)]

theorem valid_many (hv : Valid (c :: u)) (k : ℕ) :
    Valid (List.replicate k c ++ c :: u) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,Valid,List.length_append,
      List.length_replicate,List.length_cons]
    have := hv.1
    exact ⟨by omega,ih⟩

theorem shrink_expand (hr : Reduced g v) (hv : Valid v) (hz : z.length = slots g v) :
    Valid (expand g v z) ∧ shrink g (expand g v z) = v := by
  induction v generalizing g z with
  | nil => exact ⟨trivial,rfl⟩
  | cons c v ih =>
    rw [slots] at hz
    have base (y : Word) (hy : y.length = slots (move g c) v) :
        Valid (c :: expand (move g c) v y) ∧ shrink g (c :: expand (move g c) v y) = c :: v := by
      obtain ⟨ha,hb⟩ := ih hr.2 hv.2 hy
      constructor
      · exact ⟨by rw [expand_len _ hy]; have := hv.1; omega,ha⟩
      · rw [shrink,hb,join,ite_eq_right hr.1]
    by_cases hs : Slot g (c :: v)
    · rw [ite_eq_left hs] at hz
      cases z with
      | nil => simp at hz
      | cons k z =>
        simp at hz
        rw [expand_repeat hs]
        exact ⟨valid_many (base z hz).1 k,shrink_many hs (base z hz).2 k⟩
    · rw [ite_eq_right hs,Nat.add_zero] at hz
      rw [expand,ite_eq_right hs]
      exact base z hz

theorem expand_surjective (g : ℕ) (u : Word) :
    ∃ z, z.length = slots g (shrink g u) ∧ expand g (shrink g u) z = u := by
  induction u generalizing g with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c u ih =>
    obtain ⟨z,hz,he⟩ := ih (move g c)
    rw [shrink,join]
    split
    next hd =>
      generalize shrink (move g c) u = w at *
      cases w with
      | nil => exact (hd.1.1.1 rfl).elim
      | cons a v =>
        have e : c = a := hd.2
        subst a
        have ha := hd.1
        have hg : g ≤ c := ha.1.2.1
        have hm : move g c = c := by unfold move; omega
        have hs : Slot (move g c) (c :: v) :=
          ⟨⟨ha.1.1,hm.le,ha.1.2.2⟩,ha.2⟩
        have h' : move (move g c) c = move g c := by rw [hm]; unfold move; omega
        rw [slots,ite_eq_left hs,h'] at hz
        cases z with
        | nil => simp at hz
        | cons k z =>
          refine ⟨(k+1)::z,by rw [slots,ite_eq_left ha]; exact hz,?_⟩
          rw [expand_repeat hs,h'] at he
          rw [expand_repeat ha,List.replicate_succ,List.cons_append,he]
    next hd =>
      by_cases h : Slot g (c :: shrink (move g c) u)
      · exact ⟨0 :: z,by simp [slots,h,hz],by rw [expand_repeat h,he]; rfl⟩
      · exact ⟨z,by simp [slots,h,hz],by rw [expand,ite_eq_right h,he]⟩


theorem expand_injective (hr : Reduced g v) (hv : Valid v)
    (hz : z.length = slots g v) (hy : y.length = slots g v)
    (he : expand g v z = expand g v y) : z = y := by
  induction v generalizing g z y with
  | nil =>
    rw [slots] at hz hy
    rw [List.eq_nil_of_length_eq_zero hz,List.eq_nil_of_length_eq_zero hy]
  | cons c v ih =>
    rw [slots] at hz hy
    by_cases hs : Slot g (c :: v)
    · rw [ite_eq_left hs] at hz hy
      cases z with
      | nil => simp at hz
      | cons k z =>
        cases y with
        | nil => simp at hy
        | cons j y =>
          simp at hz hy
          have bound (k j : ℕ) (z y : Word) (ha : z.length = slots (move g c) v)
              (hb : y.length = slots (move g c) v)
              (e : expand g (c :: v) (k :: z) = expand g (c :: v) (j :: y)) : j ≤ k := by
            by_contra! h
            obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
            rw [expand_repeat hs,expand_repeat hs,show k+1+l = k+(l+1) by omega,
              List.replicate_add,List.append_assoc,List.append_cancel_left_eq,
              List.replicate_succ,List.cons_append,List.cons.injEq] at e
            have ht := (shrink_expand hr hv (z:=l :: y) (by simp [slots,hs,hb])).2
            rw [expand_repeat hs,← e.2] at ht
            have hu := (shrink_threshold hs _).mpr ht
            rw [(shrink_expand hr.2 hv.2 ha).2] at hu
            have := congrArg List.length hu
            simp at this
          have ej := le_antisymm (bound k j z y hz hy he) (bound j k y z hy hz he.symm)
          subst j
          rw [expand_repeat hs,expand_repeat hs,List.append_cancel_left_eq,
            List.cons.injEq] at he
          exact congrArg (List.cons k) (ih hr.2 hv.2 hz hy he.2)
    · rw [ite_eq_right hs,Nat.add_zero] at hz hy
      rw [expand,expand,ite_eq_right hs,ite_eq_right hs,List.cons.injEq] at he
      exact ih hr.2 hv.2 hz hy he.2

/-- Lemma 3.2. Each expanded prefix determines exactly one core and list
of extra lengths. The inverse is total on those data. -/
theorem clone_bijection (i j : ℕ) :
    Function.Bijective (fun p : {p : Word × Word // p.1 ∈ cores i j ∧
        p.2.length = slots 0 p.1} =>
      (⟨expand 0 p.val.1 p.val.2,by
        obtain ⟨hv,hr,_⟩ := mem_cores.mp p.property.1
        obtain ⟨ha,hb⟩ := shrink_expand hr hv p.property.2
        exact ⟨ha,(shrink_core ha).mp (hb.symm ▸ p.property.1)⟩⟩ :
          {w : Word // Valid w ∧ rises w = true ∧ 0 < last w ∧ I w = i ∧ J w = j})) := by
  constructor
  · rintro ⟨⟨v,z⟩,h,hz⟩ ⟨⟨w,y⟩,a,hy⟩ he
    obtain ⟨hv,hr,_⟩ := mem_cores.mp h
    obtain ⟨hw,hs,_⟩ := mem_cores.mp a
    have e : expand 0 v z = expand 0 w y := congrArg Subtype.val he
    have eq : v = w := (shrink_expand hr hv hz).2.symm.trans
      ((congrArg (shrink 0) e).trans (shrink_expand hs hw hy).2)
    subst w
    exact Subtype.ext (Prod.ext rfl (expand_injective hr hv hz hy e))
  · rintro ⟨w,hv,hh⟩
    obtain ⟨z,hz,e⟩ := expand_surjective 0 w
    exact ⟨⟨(shrink 0 w,z),(shrink_core hv).mpr hh,hz⟩,Subtype.ext e⟩
end DPS
