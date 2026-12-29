module

public import DPS.Prefix

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j c z : ℕ}

theorem left_split (hw : w ≠ []) (hh : 0 < H w) (hl : last w = 0)
    (hj : H w ≤ j) (hg : Good w) (i : ℕ) (hw' : H w < w.length) :
    ∃ z s, LoopAt w i z ∧ (∀ c ∈ s, z = 1 → c ≠ H w) ∧
      (Canon w → ∃ c ∈ s, Pick w j z c) ∧
      B^z * L w i j = X * ∑ c ∈ s, nextL w i j c := by
  have eq := left_eq w i j
  simp only [Done,hl,lt_self_iff_false,false_and,↓reduceIte,zero_add] at eq
  let t := range (w.length+1)
  have hm : H w ∈ t := mem_range.mpr (by omega)
  by_cases h : first w = H w ∧ H w + 1 + i ≤ w.length
  · refine ⟨1,t.erase (H w),⟨le_rfl,by simp [h]⟩,
      fun c ht _ => (mem_erase.mp ht).1,?_,?_⟩
    · intro hc
      by_cases he : H w = j
      · exact ⟨0,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,hc,by omega⟩
      · exact ⟨H w + 1,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,hc,by omega⟩
    · have e := sum_erase_add t (nextL w i j) hm
      rw [canon_loop hw ⟨h.1,hg.2⟩ hh hl h.2] at e
      rw [pow_one,B,sub_mul,one_mul]
      exact sub_eq_iff_eq_add.mpr (by rw [← mul_add,e]; exact eq)
  · exact ⟨0,t,⟨by decide,by simp [h]⟩,fun _ _ he => by contradiction,
      fun hc => ⟨H w,hm,hc,Or.inl ⟨rfl,rfl⟩⟩,by rw [pow_zero,one_mul]; exact eq⟩

/-- An independent proof of the prefix denominator bound. The induction
measure also bounds the normalized degree. -/
theorem normalize_left (j : ℕ) (w : Word) (i : ℕ) (hh : 0 < H w) (hl : last w = 0)
    (hj : H w ≤ j) (hg : Good w) (hw' : H w < w.length) :
    Pos (B ^ poles w j * L w i j) (bd w i j) (Canon w) := by
  induction h : bd w i j using Nat.strong_induction_on generalizing w i with
  | ind n ih =>
    have hw := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    have hn : 0 < n := by rw [← h,bd]; omega
    obtain ⟨z,s,hz,hs,pick,eq⟩ := left_split hw hh hl hj hg i hw'
    have hz' : z ≤ poles w j := by unfold poles; have := hz.1; omega
    rw [show B ^ poles w j * L w i j = X * (∑ c ∈ s, B^(poles w j-z) * nextL w i j c) by
      rw [← mul_sum,mul_left_comm,← eq,← mul_assoc,← pow_add,Nat.sub_add_cancel hz']]
    apply Pos.xmul (d:=n-1) _ (by omega)
    apply Pos.sum _ pick
    intro c hc
    have pk := pick_info hw hh hz hj (c:=c)
    unfold nextL
    split
    next hf =>
      by_cases good : Good (c :: w)
      · obtain ⟨co,_⟩ := good_cost good
        have hp : Pick w j z c → Canon (c :: w) ∧ H (c :: w) ≤ j ∧
            poles (c :: w) j = poles w j - z := by
          intro p
          exact ((pk p).2.resolve_right (fun a => a.1 good)).2
        have hb := h_bounds w c
        have hc' := good.1
        rw [first_cons] at hc'
        have hl' : last (c :: w) = 0 := by
          rw [last_cons hw,hl,ite_eq_right (by omega)]
        have ht := List.cons_ne_nil c w
        rw [co,Nat.sub_zero]
        by_cases hle : H (c :: w) ≤ j
        · have he := good_bounds hg hj hz (hs c hc) hle good hf
          rw [h] at he
          have hh' := ih (bd (c :: w) (i-di w c) j) (by omega) (c :: w) (i-di w c)
            (by omega) hl' hle good (by rw [List.length_cons]; omega) rfl
          exact hh'.raise he.1 he.2 (fun p => ⟨(hp p).2.2,(hp p).1⟩)
        · rw [left_vanish ht hl' (by omega),mul_zero]
          exact Pos.zero (fun p => hle (hp p).2.1)
      · have e := bad_bounds hj hz good hf
        rw [h] at e
        have t := terminal good (i-di w c) (j-dj w c)
        have t' : Pos (B^0 * L (c :: w) (i-di w c) (j-dj w c)) (i-di w c + (j-dj w c)) (Ready (c :: w) (i-di w c) (j-dj w c)) := by
          rw [pow_zero,one_mul]; exact t
        apply t'.raise (Nat.zero_le _) (by simpa using e)
        intro p
        have u := (pk p).2.resolve_left (fun a => good a.1)
        exact ⟨u.2.1.symm,u.2.2⟩
    next hf =>
      rw [mul_zero]
      exact Pos.zero (fun p => hf (pk p).1)

theorem prefix_bound (i j : ℕ) (hj : 0 < j) :
    Pos (B^j * (X * (X * L [1,0] i j))) (2*i + 3*j) True := by
  have h := normalize_left j [1,0] i (by decide) (by decide)
    (show 1 ≤ j from hj) (by unfold Good; decide) (by decide)
  have he : poles [1,0] j = j := by
    unfold poles; rw [show H [1,0] = 1 by rfl]; omega
  have hd : bd [1,0] i j = i + j + 2 * (j-1) + i := by
    unfold bd gap slack
    rw [show H [1,0] = 1 by rfl,show first [1,0] = 1 by rfl]
    simp
  rw [hd,he] at h
  rw [mul_left_comm (B^j),mul_left_comm (B^j)]
  exact ((h.xmul le_rfl).xmul (by omega : _ ≤ 2*i+3*j)).weaken le_rfl
    (fun _ => by unfold Canon; decide)

end
end DPS
