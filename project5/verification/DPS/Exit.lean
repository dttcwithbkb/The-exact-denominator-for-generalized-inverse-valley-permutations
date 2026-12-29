module

public import DPS.GapStats

@[expose] public section

namespace DPS
open Finset
variable {u w : Word} {h i j c a n : ℕ}

/-- Residual word to the left of the maximum. Each corank in u
excludes the h ascent tops, the maximum and one mandatory extra gap. -/
def extend (w u : Word) := u.map (fun x => H w + 2 + x) ++ (0 :: w)

@[simp] theorem extend_nil : extend w [] = 0 :: w := rfl
theorem extend_cons (w u : Word) (x : ℕ) :
    extend w (x :: u) = (H w + 2 + x) :: extend w u := rfl

theorem E_len (u : Word) (x : ℕ) : E u x ≤ u.length := by
  induction u generalizing x with
  | nil => simp [E]
  | cons c v ih =>
    rw [E,List.length_cons]
    have := ih x
    have := ih (x-1)
    have := ih c
    split <;> omega

theorem extend_height (w u : Word) (a : ℕ) :
    H (extend w (a :: u)) = H w + 1 + H₀ (a :: u) := by
  induction u generalizing a with
  | nil => simp [extend_cons,H,H₀,inc]
  | cons c u ih =>
    rw [extend_cons,H,ih,H₀,inc,extend_cons,first_cons]
    split_ifs <;> omega

theorem extend_E (hc : Canon w) (hn : w ≠ []) (u : Word) (a : ℕ) :
    E (extend w u) (H w + 2 + a) = H w + 1 + E u a := by
  induction u generalizing a with
  | nil =>
    rw [extend_nil,E,E,ite_eq_left (by omega),E_zero,canon_E hn hc]; omega
  | cons c u ih =>
    rw [extend_cons,E,E]
    by_cases h : c < a
    · rw [ite_eq_left h,ite_eq_left (by omega),
        show H w+2+a-1 = H w+2+(a-1) by omega,ih,ih]
      omega
    · rw [ite_eq_right h,ite_eq_right (by omega),ih]

theorem extend_low (hc : Canon w) (hn : w ≠ []) (hh : 0 < H w)
    (u : Word) (h : c < H w+2) : 0 < dj (extend w u) c := by
  have he : E (extend w u) c ≤ H w := by
    induction u with
    | nil =>
      rw [extend_nil,E]; split
      · rw [canon_E hn hc,E_zero]; omega
      · rw [show c = 0 by omega,E_zero]; omega
    | cons a u ih =>
      rw [extend_cons,E,ite_eq_right (by omega)]; exact ih
  unfold dj
  cases u with
  | nil =>
    rw [extend_nil,H,inc,first_cons]
    rw [extend_nil] at he
    by_cases h0 : c = 0
    · subst c; rw [E_zero,H,inc]; split_ifs <;> omega
    · rw [ite_eq_left (by omega),H]; omega
  | cons a u =>
    rw [H,extend_height]; omega

theorem extend_cost (hc : Canon w) (hn : w ≠ []) (u : Word) (a : ℕ) :
    di (extend w u) (H w + 2 + a) = di u a + 1 ∧
    dj (extend w u) (H w + 2 + a) = H₀ (a :: u) - E u a := by
  unfold di dj
  rw [extend_E hc hn,← extend_cons,extend_height]
  have := E_le u a
  omega

/-- A finite box, used only to take a coefficient of a specified weight. -/
def box (i : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (range (i+1) ×ˢ box i n).image (fun p => p.1 :: p.2)

theorem mem_box : u ∈ box i n ↔ u.length = n ∧ ∀ x ∈ u, x ≤ i := by
  induction n generalizing u with
  | zero => cases u <;> simp [box]
  | succ n ih =>
    cases u with
    | nil => simp [box]
    | cons a u =>
      simp [box,ih]; tauto

theorem sum_box {R : Type} [AddCommMonoid R] (i n : ℕ) (g : Word → R) :
    ∑ u ∈ box i (n+1), g u = ∑ a ∈ range (i+1), ∑ u ∈ box i n, g (a :: u) := by
  rw [box,sum_image,sum_product]
  rintro ⟨a,u⟩ _ ⟨b,v⟩ _ he
  simpa using he

def cost (u : Word) := I u + u.length
theorem cost_cons (a : ℕ) (u : Word) : cost (a :: u) = cost u + (di u a + 1) := by
  unfold cost; rw [I,List.length_cons]; omega
theorem digit_le (u : Word) (x : ℕ) (hx : x ∈ u) : x ≤ cost u := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · have := E_len u x
      have := balance u x
      unfold cost; omega
    · have := ih hx; omega

def hit (i : ℕ) (u : Word) : ℤ := if cost u = i ∧ J₀ u = 0 then 1 else 0
def completions (i n : ℕ) (u : Word) := ∑ x ∈ box i n, hit i (x ++ u)

theorem complete_step (i n : ℕ) (u : Word) :
    completions i (n+1) u = ∑ a ∈ range (i+1), completions i n (a :: u) := by
  have h (g : Word → ℤ) (n : ℕ) :
      ∑ x ∈ box i (n+1), g x = ∑ a ∈ range (i+1), ∑ x ∈ box i n, g (x ++ [a]) := by
    induction n generalizing g with
    | zero => rw [sum_box]; simp [box]
    | succ n ih =>
      rw [sum_box]
      conv => rhs; rw [sum_comm,sum_box]
      apply sum_congr rfl
      intro b _
      rw [ih]
      conv => rhs; rw [sum_comm]
      simp
  unfold completions
  rw [h]; simp
end DPS
