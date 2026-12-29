module

public import DPS.Code
public import DPS.Series

@[expose] public section

/-! Count extensions to the left of a suffix ending in an ascent.
Stop precisely if the final letter is not a record and both budgets are used. -/
namespace DPS
noncomputable section
open Finset PowerSeries
variable {w u : Word} {c i j n : ℕ}

def Done (w : Word) (i j : ℕ) := 0 < last w ∧ i = 0 ∧ j = 0
instance (w : Word) (i j : ℕ) : Decidable (Done w i j) := by unfold Done; infer_instance
def Fits (w : Word) (i j c : ℕ) := di w c ≤ i ∧ dj w c ≤ j
instance (w : Word) (i j c : ℕ) : Decidable (Fits w i j c) := by unfold Fits; infer_instance

def ways (w : Word) (i j : ℕ) : ℕ → ℤ
  | 0 => if Done w i j then 1 else 0
  | n+1 => ∑ c ∈ range (w.length+1), if Fits w i j c then
      ways (c :: w) (i - di w c) (j - dj w c) n else 0

def L (w : Word) (i j : ℕ) : S := mk (ways w i j)
def nextL (w : Word) (i j c : ℕ) : S :=
  if Fits w i j c then L (c :: w) (i-di w c) (j-dj w c) else 0

theorem left_eq (w : Word) (i j : ℕ) :
    L w i j = (if Done w i j then 1 else 0) +
      DPS.X * ∑ c ∈ range (w.length+1), nextL w i j c := by
  ext n
  cases n with
  | zero => simp [L,ways,DPS.X]
  | succ n =>
    simp only [L,coeff_mk,ways,DPS.X,map_add,coeff_succ_X_mul,map_sum]
    rw [apply_ite (coeff (n+1)),map_zero,coeff_one]
    simp only [Nat.succ_ne_zero,↓reduceIte,ite_self,zero_add]
    apply sum_congr rfl
    intro c hc
    unfold nextL
    split <;> simp [L]

theorem h_bounds (w : Word) (c : ℕ) :
    H w ≤ H (c :: w) ∧ H (c :: w) ≤ H w + 1 := by
  rw [H,inc]; split <;> omega

theorem fits_bound (hf : Fits w i j c) : c ≤ H w + 1 + i := by
  have := E_cost w c
  have := balance w c
  have := h_bounds w c
  unfold Fits at hf
  omega

/-- The large-length cutoff is local to a suffix. It continues to hold
after *every* admissible step, even when that step uses up some budget. -/
theorem ways_stable (n : ℕ) (hw : H w + 1 + i ≤ w.length)
    (hu : H u + 1 + i ≤ u.length) (hh : H w = H u) (hf : first w = first u)
    (he : E w = E u) (hl : last w = 0 ↔ last u = 0) (j : ℕ) :
    ways w i j n = ways u i j n := by
  induction n generalizing w u i j with
  | zero =>
    have : Done w i j ↔ Done u i j := by unfold Done; omega
    simp [ways,this]
  | succ n ih =>
    have cut (v : Word) (hv : H v + 1 + i ≤ v.length) :
        ways v i j (n+1) = ∑ c ∈ range (H v + 1 + i + 1), if Fits v i j c then
          ways (c :: v) (i-di v c) (j-dj v c) n else 0 := by
      rw [ways]
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ hv))
      intro c _ hc
      rw [mem_range] at hc
      exact ite_eq_right (fun h => hc (Nat.lt_succ_of_le (fits_bound h)))
    rw [cut w hw,cut u hu,hh]
    apply sum_congr rfl
    intro c _
    have h : H (c :: w) = H (c :: u) := by simp [H,inc,hh,hf]
    have a : di w c = di u c := by simp [di,he]
    have b : dj w c = dj u c := by simp [dj,h,he]
    simp only [Fits,a,b]
    split
    · have := h_bounds w c
      refine ih (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) h rfl (by funext r; simp [E,he]) ?_ _
      rw [last_cons (List.ne_nil_of_length_pos (by omega)),
        last_cons (List.ne_nil_of_length_pos (by omega))]
      grind
    · rfl

theorem left_vanish (hn : w ≠ []) (hl : last w = 0) (hj : j < H w) (i : ℕ) :
    L w i j = 0 := by
  ext n
  simp only [L,coeff_mk,map_zero]
  induction n generalizing w i j with
  | zero => simp [ways,Done,hl]
  | succ n ih =>
    rw [ways]
    apply sum_eq_zero
    intro c _
    split
    next fit =>
      have hc : 0 < c := by
        by_contra! h
        have := Nat.eq_zero_of_le_zero h
        subst c
        have := fit.2
        simp [dj,H,inc] at this
        omega
      have := h_bounds w c
      apply ih (List.cons_ne_nil _ _) _ (by omega)
      simp [last_cons hn,hl,hc.ne']
    · rfl

def Good (w : Word) := H w ≤ first w ∧ E w (H w) = H w
def Canon (w : Word) := first w = H w ∧ E w (H w) = H w

theorem top_fail (hw : first w < H w) : E w (H w + 1) < H w + 1 := by
  cases w with
  | nil => simp [H] at hw
  | cons a v =>
    rw [first_cons] at hw
    rw [E,ite_eq_left (by omega)]
    have := E_le v a
    have := E_le v (H (a :: v) + 1 - 1)
    omega

theorem good_prev (hg : Good (c :: w)) : Good w := by
  obtain ⟨hc,he⟩ := hg
  rw [first_cons] at hc
  rw [E,ite_eq_right (by omega)] at he
  by_cases h : first w < c
  · have hh : H (c :: w) = H w + 1 := by simp [H,inc,h]
    rw [hh] at he
    have := E_mono w (show H w ≤ H w + 1 by omega)
    have := E_le w (H w)
    exact ⟨le_of_not_gt (fun ht => (top_fail ht).ne he),by omega⟩
  · have hh : H (c :: w) = H w := by simp [H,inc,h]
    rw [hh] at he hc; exact ⟨by omega,he⟩

theorem good_cost (hg : Good (c :: w)) : dj w c = 0 ∧ di w c + H (c :: w) = c := by
  obtain ⟨hc,he⟩ := hg
  rw [first_cons] at hc
  rw [E,ite_eq_right (by omega)] at he
  have := E_mono w hc
  have := balance w c
  omega

theorem bad_cost (hg : ¬Good w) (c : ℕ) : 0 < di w c + dj w c := by
  by_contra! h
  have := balance w c
  apply hg
  apply good_prev (c:=c)
  have ec : H (c :: w) = c := by omega
  rw [Good,first_cons,ec,E,ite_eq_right (by omega)]; constructor <;> omega

theorem canon_E (hn : w ≠ []) (hc : Canon w) (r : ℕ) : E w r = min r (H w + 1) := by
  have hz : E w (H w + 1) = H w + 1 := by
    have h := E_le w (H w + 1)
    cases w with
    | nil => contradiction
    | cons a v =>
      obtain ⟨ha,hb⟩ := hc
      rw [first_cons] at ha
      rw [E,ite_eq_right (by omega)] at hb
      rw [E,ite_eq_left (by omega)] at h ⊢
      have : E v a = H (a :: v) := congrArg (E v) ha |>.trans hb
      omega
  have := E_H w r
  by_cases hr : r ≤ H w + 1
  · have := E_mono w hr
    have := E_le w r
    omega
  · have := E_mono w (show H w + 1 ≤ r by omega)
    split_ifs at * <;> omega

end
end DPS
