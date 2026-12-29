module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Right-looking codes. An entry counts larger letters strictly to its right.
The order of letters is the ordinary order, so zero denotes a suffix maximum. -/
namespace DPS
open Finset
abbrev Word := List ℕ

def Valid : Word → Prop
  | [] => True
  | c :: w => c ≤ w.length ∧ Valid w

def codes : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => ((range (n+1)) ×ˢ codes n).image (fun p => p.1 :: p.2)

@[simp] theorem mem_codes {w : Word} {n : ℕ} :
    w ∈ codes n ↔ w.length = n ∧ Valid w := by
  induction n generalizing w with
  | zero => cases w <;> simp [codes, Valid]
  | succ n ih =>
    cases w with
    | nil => simp [codes]
    | cons c w =>
      simp [codes, ih, Valid]
      grind

theorem sum_codes {R : Type} [AddCommMonoid R] (n : ℕ) (g : Word → R) :
    ∑ w ∈ codes (n+1), g w = ∑ c ∈ range (n+1), ∑ w ∈ codes n, g (c :: w) := by
  rw [codes, sum_image, sum_product]
  rintro ⟨a,x⟩ _ ⟨b,y⟩ _ h
  simpa using h

/-- Number of ascents, first corank and maximum length of an increasing
subsequence restricted to the top r values. -/
def first (w : Word) := w.headD 0
def inc (c : ℕ) (w : Word) := if first w < c then 1 else 0
def H : Word → ℕ
  | [] => 0
  | c :: w => H w + inc c w
def E : Word → ℕ → ℕ
  | [], _ => 0
  | c :: w, r => if c < r then max (E w (r-1)) (E w c + 1) else E w r

def di (w : Word) (c : ℕ) := c - E w c
def dj (w : Word) (c : ℕ) := H (c :: w) - E w c
def I : Word → ℕ
  | [] => 0
  | c :: w => I w + di w c
def J : Word → ℕ
  | [] => 0
  | c :: w => J w + dj w c

@[simp] theorem first_cons (c : ℕ) (w : Word) : first (c :: w) = c := rfl

theorem E_le (w : Word) (r : ℕ) : E w r ≤ r := by
  induction w generalizing r with
  | nil => simp [E]
  | cons c w ih =>
    rw [E]
    have := ih (r-1)
    have := ih c
    have := ih r
    split <;> omega

@[simp] theorem E_zero (w : Word) : E w 0 = 0 := Nat.eq_zero_of_le_zero (E_le w _)

theorem E_mono (w : Word) {r s : ℕ} (hrs : r ≤ s) :
    E w r ≤ E w s ∧ E w s ≤ E w r + (s-r) := by
  induction w generalizing r s with
  | nil => simp [E]
  | cons c w ih =>
    rw [E, E]
    split <;> split
    · have := ih (show r-1 ≤ s-1 by omega)
      omega
    · omega
    · have := ih (show r ≤ s-1 by omega)
      have := ih (show r ≤ c by omega)
      omega
    · exact ih hrs

theorem E_H (w : Word) (r : ℕ) : E w r ≤ H w + (if first w < r then 1 else 0) := by
  induction w generalizing r with
  | nil => simp [E,H]
  | cons c w ih =>
    rw [E, H, first_cons, inc]
    have := ih (r-1)
    have := ih c
    have := ih r
    split_ifs at * <;> omega

theorem E_cost (w : Word) (c : ℕ) : E w c ≤ H (c :: w) := E_H w c

theorem balance (w : Word) (c : ℕ) :
    di w c + E w c = c ∧ dj w c + E w c = H (c :: w) :=
  ⟨Nat.sub_add_cancel (E_le w c), Nat.sub_add_cancel (E_cost w c)⟩

/-- Corank of the final letter and its zero-based rank. -/
def last : Word → ℕ
  | [] => 0
  | c :: w => last w + if c ≤ last w ∧ w ≠ [] then 1 else 0

def rank (w : Word) := w.length - 1 - last w

def rises : Word → Bool
  | [] | [_] => false
  | [c,_] => c > 0
  | _ :: a :: b :: w => rises (a :: b :: w)

theorem rises_cons {w : Word} (hw : 2 ≤ w.length) (c : ℕ) :
    rises (c :: w) = rises w := by
  match w with
  | [] | [_] => simp at hw
  | _ :: _ :: _ => rfl

theorem last_cons {w : Word} (hw : w ≠ []) (c : ℕ) :
    last (c :: w) = last w + if c ≤ last w then 1 else 0 := by simp [last, hw]

theorem last_lt (w : Word) (hw : w ≠ []) : last w < w.length := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    by_cases h : w = []
    · simp [h, last]
    rw [last_cons h, List.length_cons]
    specialize ih h
    split <;> omega

end DPS
