module

public import DPS.Poles

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j d c : ℕ} {f : S} {a b : ℚ}

/-- Evaluation at one, defined only by an actual polynomial witness. -/
def Has (f : S) (a : ℚ) := ∃ p : Poly, (p : S) = f ∧ atQ 1 p = a
def readOne (f : S) : ℚ := by
  classical
  exact if h : ∃ p : Poly, (p : S) = f then atQ 1 h.choose else 0

theorem Has.read (h : Has f a) : readOne f = a := by
  obtain ⟨p,rfl,rfl⟩ := h
  unfold readOne
  split
  next h => rw [Polynomial.coe_injective ℤ h.choose_spec]
  next h => exact (h ⟨p,rfl⟩).elim

theorem Has.unique (ha : Has f a) (hb : Has f b) : a = b := ha.read.symm.trans hb.read
theorem Has.zero : Has 0 0 := ⟨0,by simp,by simp⟩
theorem Has.one : Has 1 1 := ⟨1,by simp,by simp⟩
theorem Has.xmul (h : Has f a) : Has (X*f) a := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨Polynomial.X*p,by simp [X],by simp [atQ_X]⟩

theorem Has.sum {s : Finset ℕ} {f : ℕ → S} {u : ℕ → ℚ}
    (h : ∀ k ∈ s, Has (f k) (u k)) : Has (∑ k ∈ s, f k) (∑ k ∈ s, u k) := by
  induction s using Finset.induction_on with
  | empty => simpa using Has.zero
  | @insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk]
    obtain ⟨p,hp,hq⟩ := h k (mem_insert_self ..)
    obtain ⟨q,ha,hb⟩ := ih fun m hm => h m (mem_insert_of_mem hm)
    exact ⟨p+q,by rw [Polynomial.coe_add,hp,ha],by rw [map_add,hq,hb]⟩

theorem Has.higher {e : ℕ} (h : Has (B^d*f) a) (hd : d < e) :
    Has (B^e*f) 0 := by
  obtain ⟨p,hp,_⟩ := h
  refine ⟨(1-Polynomial.X)^(e-d)*p,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_X,hp]
    change B^(e-d)*(B^d*f) = _
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hd.le]
  · rw [map_mul,map_pow,map_sub,map_one,atQ_X,sub_self,zero_pow (by omega),zero_mul]

theorem pos_has {P : Prop} (h : Pos f d P) : Has f (readOne f) := by
  obtain ⟨a,b,⟨p,he,_,_,hb⟩,_⟩ := h
  have hh : Has f b := ⟨p,he,hb⟩
  rw [hh.read]; exact hh

/-- At a positive order only good successors at the required height survive. -/
theorem higher_left (hw : 0 < H w) (hl : last w = 0) (hn : H w < w.length)
    (i j : ℕ) (hd : 0 < d) (hs : Good w → j < H w + d - 1) :
    Has (B^d*L w i j) 0 := by
  by_cases hg : Good w
  · by_cases hj : H w ≤ j
    · apply (pos_has (normalize_left j w i hw hl hj hg hn)).higher
      unfold poles; have := hs hg; omega
    · rw [left_vanish (List.ne_nil_of_length_pos (by omega)) hl (by omega),mul_zero]
      exact Has.zero
  · have h := pos_has (terminal hg i j)
    have h' : Has (B^0*L w i j) (readOne (L w i j)) := by simpa using h
    exact h'.higher hd

theorem higher_next (hw : 0 < H w) (hl : last w = 0) (hn : H w < w.length)
    (i j : ℕ) (hd : 0 < d) (hs : Good (c :: w) → j < H (c :: w) + d - 1) :
    Has (B^d*nextL w i j c) 0 := by
  unfold nextL
  split
  next =>
    by_cases hg : Good (c :: w)
    · have := h_bounds w c
      have hc : H (c :: w) ≤ c := hg.1
      have h : last (c :: w) = 0 := by
        rw [last_cons (List.ne_nil_of_length_pos (by omega)),hl,ite_eq_right (by omega)]
      exact higher_left (by omega) h (by rw [List.length_cons]; omega) _ _ hd
        (fun a => lt_of_le_of_lt (Nat.sub_le ..) (hs a))
    · have he := pos_has (terminal hg (i-di w c) (j-dj w c))
      have ht : Has (B^0 * L (c :: w) (i-di w c) (j-dj w c)) _ :=
        (by rw [pow_zero,one_mul]; exact he : Has _ (readOne (L (c :: w) (i-di w c) (j-dj w c))))
      exact ht.higher hd
  next => rw [mul_zero]; exact Has.zero

theorem good_down (hg : Good w) (ha : H w ≤ c) (hb : c ≤ first w) :
    H (c :: w) = H w ∧ Good (c :: w) ∧ di w c = c-H w ∧ dj w c = 0 := by
  have h : H (c :: w) = H w := by simp [H,inc,hb.not_gt]
  have hn : Good (c :: w) := by
    rw [Good,h,first_cons,E,ite_eq_right ha.not_gt]
    exact ⟨ha,hg.2⟩
  have := good_cost hn
  exact ⟨h,hn,by omega,by omega⟩

/-- At a canonical state the geometric loop is removed once. -/
theorem residue_loop (hw : 0 < H w) (hc : Canon w) (hl : last w = 0)
    (hn : H w + 1 + i ≤ w.length) (j : ℕ) (d : ℕ) :
    B^(d+1)*L w i j =
      X * ∑ c ∈ (range (w.length+1)).erase (H w), B^d*nextL w i j c := by
  have e := left_eq w i j
  simp only [Done,hl,lt_self_iff_false,false_and,↓reduceIte,zero_add] at e
  rw [← sum_erase_add _ _ (show H w ∈ range (w.length+1) from mem_range.mpr (by omega)),
    canon_loop (List.ne_nil_of_length_pos (by omega)) hc hw hl hn,mul_add] at e
  have he : B*L w i j = X * ∑ c ∈ (range (w.length+1)).erase (H w), nextL w i j c := by
    rw [B,sub_mul,one_mul,sub_eq_iff_eq_add]; exact e
  rw [pow_succ,mul_assoc,he,mul_left_comm,mul_sum]

end
end DPS
