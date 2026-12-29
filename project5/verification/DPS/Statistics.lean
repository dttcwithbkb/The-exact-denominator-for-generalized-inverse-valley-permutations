module

public import DPS.Code
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Original statistics on one-line notation, independent of the code.
Indices for majFrom are one-based. In ext the initial letter x is compulsory
and is not counted a second time. -/
namespace DPS
open List
variable {x y : ℕ} {w v : Word}

def G (w : Word) (x : ℕ) := (w.filter (fun y => x < y)).length
def smaller (w : Word) (x : ℕ) := (w.filter (fun y => y < x)).length

def ext : Word → ℕ → ℕ
  | [], _ => 0
  | y :: w, x => if x < y then max (ext w x) (ext w y + 1) else ext w x

def raj : Word → ℕ
  | [] => 0
  | x :: w => (w.length - ext w x) + raj w

def inv : Word → ℕ
  | [] => 0
  | x :: w => smaller w x + inv w

def majFrom : ℕ → Word → ℕ
  | _, [] | _, [_] => 0
  | k, x :: y :: w => (if y < x then k else 0) + majFrom (k+1) (y :: w)
def maj := majFrom 1

/-- All entries of v follow x, in their original order. -/
def Continues (w : Word) (x : ℕ) (v : Word) :=
  v <+ w ∧ (x :: v).Pairwise (· < ·)

theorem ext_max (w : Word) (x : ℕ) :
    (∃ v, Continues w x v ∧ v.length = ext w x) ∧
    (∀ v, Continues w x v → v.length ≤ ext w x) := by
  induction w generalizing x with
  | nil => simp [Continues, ext]
  | cons y w ih =>
    obtain ⟨⟨v,⟨hv,sv⟩,lv⟩,bv⟩ := ih x
    obtain ⟨⟨u,⟨hu,su⟩,lu⟩,bu⟩ := ih y
    rw [ext]
    constructor
    · by_cases h : x < y ∧ ext w x < ext w y + 1
      · refine ⟨y :: u,⟨hu.cons_cons y,pairwise_cons.mpr ⟨?_,su⟩⟩,?_⟩
        · intro a ha
          rcases mem_cons.mp ha with rfl|ha
          · exact h.1
          · exact lt_trans h.1 ((pairwise_cons.mp su).1 _ ha)
        · simp [h.1,max_eq_right h.2.le,lu]
      · exact ⟨v,⟨hv.cons y,sv⟩,by split <;> omega⟩
    · rintro a ⟨ha,sa⟩
      rcases sublist_cons_iff.mp ha with ha|⟨r,rfl,hr⟩
      · have := bv a ⟨ha,sa⟩
        split <;> omega
      · have hs := pairwise_cons.mp sa
        have := bu r ⟨hr,hs.2⟩
        rw [ite_eq_left (hs.1 y mem_cons_self),length_cons]; omega

theorem G_cons (w : Word) (x y : ℕ) :
    G (y :: w) x = G w x + if x < y then 1 else 0 := by
  simp [G,filter_cons]; split <;> simp
theorem G_anti (w : Word) (h : x ≤ y) : G w y ≤ G w x := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => rw [G_cons,G_cons]; split_ifs <;> omega

theorem G_strict (hy : y ∈ w) (h : x < y) : G w y < G w x := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [G_cons,G_cons]
    rcases mem_cons.mp hy with rfl|hy
    · have := G_anti w h.le
      split_ifs <;> omega
    · specialize ih hy; split_ifs <;> omega

theorem G_compl (hx : x ∉ w) : G w x + smaller w x = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [mem_cons,not_or] at hx
    have := ih hx.2
    rw [G_cons, length_cons]
    have e : smaller (a :: w) x = smaller w x + if a < x then 1 else 0 := by
      simp [smaller,filter_cons]; split <;> simp
    rw [e]; split_ifs <;> omega

def encode : Word → Word
  | [] => []
  | x :: w => G w x :: encode w

@[simp] theorem length_encode (w : Word) : (encode w).length = w.length := by
  induction w <;> simp_all [encode]

theorem valid_encode (w : Word) : Valid (encode w) := by
  induction w with
  | nil => trivial
  | cons x w ih =>
    rw [encode,Valid,length_encode]
    exact ⟨length_filter_le _ _,ih⟩

theorem ext_code (w : Word) (x : ℕ) : E (encode w) (G w x) = ext w x := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    rw [encode,G_cons,E,ext]
    by_cases h : x < y
    · have := G_anti w h.le
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega),Nat.add_sub_cancel,ih,ih]
    · have := G_anti w (le_of_not_gt h)
      rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by omega),Nat.add_zero,ih]

theorem H_code (x y : ℕ) (w : Word) :
    H (encode (x :: y :: w)) = H (encode (y :: w)) + if x < y then 1 else 0 := by
  rw [encode,H,inc,G_cons]
  have h : first (encode (y :: w)) = G w y := rfl
  rw [h]
  by_cases ha : x < y
  · have := G_anti w ha.le
    split_ifs <;> omega
  · have := G_anti w (le_of_not_gt ha)
    split_ifs <;> omega

theorem maj_shift (hw : w.Nodup) (k : ℕ) :
    majFrom (k+1) w + H (encode w) = majFrom k w + (w.length-1) := by
  induction w generalizing k with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      have hx : x ≠ y := by simp at hw; tauto
      have ht := ih (nodup_cons.mp hw).2 (k+1)
      simp only [majFrom,H_code]
      simp only [length_cons] at *
      split_ifs <;> omega

theorem maj_code (hw : (x :: w).Nodup) :
    maj (x :: w) + H (encode (x :: w)) = maj w + w.length := by
  cases w with
  | nil => rfl
  | cons y w =>
    have hx : x ≠ y := by simp at hw; tauto
    have := maj_shift (nodup_cons.mp hw).2 1
    unfold maj
    rw [majFrom,H_code]
    simp only [length_cons] at *
    split_ifs <;> omega

/-- Equation (1) with the two subtractions justified before passing to ℕ. -/
theorem defect_sum (hw : w.Nodup) :
    I (encode w) + inv w = raj w ∧ J (encode w) + maj w = raj w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    have hm := maj_code hw
    rw [encode] at hm
    obtain ⟨hx,ht⟩ := nodup_cons.mp hw
    specialize ih ht
    have := balance (encode w) (G w x)
    rw [ext_code] at this
    have := G_compl hx
    rw [encode,I,J,inv,raj]
    omega

end DPS
