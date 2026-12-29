module

public import DPS.Parts

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {f : ℕ → ℚ} {w : Word} {i r : ℕ}

theorem layer_weight (endc : EndCounts f) (w : Word) (i r : ℕ)
    (hw : 0 < H w) (hg : Good w) (hl : last w = 0)
    (hn : H w + 1 + i ≤ w.length) :
    Has (B^(r+1) * L w i (H w+r)) (piles (layers f r) (first w-H w) i) := by
  induction e : 2*(r+i)+slack w using Nat.strong_induction_on generalizing w i r with
  | ind n ih =>
    have hn' := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    have hs : slack w ≤ 1 := by unfold slack; split <;> omega
    have ht (c : ℕ) : slack (c :: w) ≤ 1 := by unfold slack; split <;> omega
    have hge := hg.1
    by_cases he : first w = H w
    · have hc : Canon w := ⟨he,hg.2⟩
      rw [he,Nat.sub_self,piles_zero]
      cases r with
      | zero => exact first_layer endc hw hc hl hn
      | succ r =>
        rw [residue_loop hw hc hl hn]; simp only [layers]; rw [piles_eq,min_self]
        apply Has.xmul
        apply has_except (a:=H w+1)
        · intro x hx
          exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
        · intro x hx
          let c := H w+1+x
          have ha : H (c :: w) = H w+1 := by
            rw [H,inc,he,ite_eq_left (by unfold c; omega)]
          have hk := canon_next hn' hc (show H w ≤ c by unfold c; omega)
          have co := good_cost hk
          have k : di w c = x := by unfold c at *; omega
          have hfit : Fits w i (H w+(r+1)) c := ⟨by omega,by omega⟩
          have hz : last (c :: w) = 0 := by rw [last_cons hn',hl,ite_eq_right (by unfold c; omega)]
          have hm : 2*(r+(i-x))+slack (c :: w) < n := by have := ht c; omega
          have h := ih _ hm (c :: w) (i-x) r (by omega) hk hz
            (by rw [List.length_cons]; omega) rfl
          change Has (_ * nextL w i (H w+(r+1)) c) _
          rw [nextL,ite_eq_left hfit,k,co.1,Nat.sub_zero]
          rw [ha,first_cons,show c - (H w+1) = x by unfold c; omega,
            show H w + 1 + r = H w+(r+1) by omega] at h
          exact h
        · intro c hc' h
          have hne := (mem_erase.mp hc').1
          rcases h with h|h
          · apply higher_next hw hl (by omega) _ _ (by omega)
            intro hk
            have := hk.1
            rw [first_cons] at this
            have := h_bounds w c
            omega
          · rw [nextL,ite_eq_right (fun hf => by have := fits_bound hf; omega),mul_zero]
            exact Has.zero
    · rw [residue_direct hl,piles_eq]
      apply Has.xmul
      apply has_except (a:=H w)
      · intro x hx; rw [mem_range]; omega
      · intro x hx
        let c := H w+x
        obtain ⟨ha,hk,hb,hj⟩ := good_down (c:=c) hg (by unfold c; omega) (by unfold c; omega)
        have k : di w c = x := by unfold c at *; omega
        have hfit : Fits w i (H w+r) c := ⟨by omega,by omega⟩
        have hz : last (c :: w) = 0 := by rw [last_cons hn',hl,ite_eq_right (by unfold c; omega)]
        have hm : 2*(r+(i-x))+slack (c :: w) < n := by
          unfold slack at e ⊢
          rw [first_cons,ha]
          unfold c
          split_ifs at e ⊢ <;> omega
        have h := ih _ hm (c :: w) (i-x) r (by omega) hk hz
          (by rw [List.length_cons]; omega) rfl
        change Has (_ * nextL w i (H w+r) c) _
        rw [nextL,ite_eq_left hfit,k,hj,Nat.sub_zero]
        rw [ha,first_cons,show c - H w = x by unfold c; omega] at h
        exact h
      · intro c _ h
        by_cases hle : H w ≤ c ∧ c ≤ first w
        · obtain ⟨_,_,hd,_⟩ := good_down hg hle.1 hle.2
          rw [nextL,ite_eq_right (by unfold Fits; omega),mul_zero]
          exact Has.zero
        · apply higher_next hw hl (by omega) _ _ (by omega)
          intro hcc
          have := hcc.1
          rw [first_cons] at this
          rw [H,inc] at this ⊢
          split_ifs <;> omega

theorem unsaturated (endc : EndCounts f) (w : Word) (i r : ℕ)
    (hw : 0 < H w) (hc : Canon w) (hl : last w = 0) (hn : H w < w.length) :
    Has (B^(r+1)*L w i (H w+r)) (layers f r i) := by
  induction e : H w+1+i-w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases h : H w+1+i ≤ w.length
    · simpa [hc.1,piles_zero] using layer_weight endc w i r hw ⟨hc.1.ge,hc.2⟩ hl h
    have he := List.ne_nil_of_length_pos (show 0 < w.length by omega)
    rw [residue_direct hl]
    apply Has.xmul
    let val (c : ℕ) := if c = H w then layers f r i else 0
    have hs : ∑ c ∈ range (w.length+1), val c = layers f r i := by
      simp [val,show H w < w.length + 1 by omega]
    rw [← hs]
    apply Has.sum
    intro c _
    unfold val; split
    next hx =>
      subst c
      obtain ⟨ha,hk,hb,hj⟩ := canon_up he hc le_rfl (Nat.le_succ _)
      have hz : last (H w :: w) = 0 := by simp [last_cons he,hl,hw.ne']
      have hr := ih (H w+1+i-(w.length+1)) (by omega) _ (by rw [ha]; omega) hk hz
        (by rw [List.length_cons]; omega) (by rw [ha,List.length_cons])
      rw [ha] at hr
      simpa [nextL,Fits,hb,hj] using hr
    next hx =>
      apply higher_next hw hl hn _ _ (by omega)
      intro hg
      have := hg.1
      rw [first_cons,H,inc,hc.1] at this
      rw [H,inc,hc.1]
      split_ifs <;> omega

theorem C_layers (endc : EndCounts f) (i r : ℕ) : (C i (r+1) : ℚ) = layers f r i := by
  have h := unsaturated endc [1,0] i r (by decide) (by unfold Canon; decide) (by rfl) (by decide)
  rw [show H [1,0] = 1 by rfl,add_comm 1 r] at h
  have hh := h.xmul.xmul
  have hh' : Has (B^(r+1)*P i (r+1) 0) (layers f r i) := by
    rw [P_eq,ite_eq_right (by omega),zero_add,mul_left_comm (B^(r+1)),mul_left_comm (B^(r+1))]
    exact hh
  exact Has.unique ⟨_,prefix_norm _ _,prefix_one _ _ (by omega)⟩ hh'
end
end DPS
