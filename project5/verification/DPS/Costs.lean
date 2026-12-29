module

public import DPS.Insert

@[expose] public section

namespace DPS
variable {w : Word} {d : ℕ}

theorem bump_lt (d c r : ℕ) : bump d c < bump d r ↔ c < r := by
  unfold bump; split_ifs <;> omega

def Cut (r t d : ℕ) := (t = r ∧ r ≤ d) ∨ (t = r+1 ∧ d ≤ r)

theorem cut_take (d c : ℕ) : Cut c (bump d c) (rest d c) := by
  unfold Cut bump rest; split_ifs <;> omega

/-- In the descent case a new final value cannot improve a continuation.
The statement includes the possibility of equality of the two insertion ranks. -/
theorem E_push (hv : Valid w) (hd : d ≤ w.length) (r : ℕ) (hr : r ≤ w.length) :
    ∀ t, Cut r t d → let a := E (push w d) t
    E w r ≤ a ∧ a ≤ E w r + (t-r) ∧
    (d = 0 → t = r+1 → a = E w r + 1) ∧ (last w < d → a = E w r) := by
  induction w generalizing r d with
  | nil =>
    simp at hd hr
    subst r d
    intro t ht
    unfold Cut at ht
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals decide
  | cons c w ih =>
    intro t ht0
    unfold Cut at ht0
    dsimp only
    rw [Valid] at hv
    by_cases hn : w = []
    · subst w
      simp at hv hd hr
      have hc : c = 0 := hv.1
      subst c
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      all_goals obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      all_goals obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      all_goals first | omega | decide
    have ht := rest_le hv.1 hd
    have cmp := step_cmp hn c d
    simp only [List.length_cons] at hr
    have hc : bump d c < t ↔ c < r := by unfold bump; split <;> omega
    simp only [push,E,hc]
    -- At a tie d = r the new letter can be on either side of the cut.
    have : d = 0 → rest d c = 0 ∧ bump d c = c+1 := by rintro rfl; simp [rest,bump]
    have : bump d c ≤ c + (t-r) ∨ r ≤ c := by unfold bump; split <;> omega
    by_cases h : c < r
    · simp only [h, ↓reduceIte]
      have h₁ := ih hv.2 ht c hv.1 _ (cut_take d c)
      have h₂ := ih hv.2 ht (r-1) (by omega) (t-1)
        (by unfold Cut rest; split <;> omega)
      dsimp only at h₁ h₂
      omega
    · simp only [h, ↓reduceIte]
      have h₁ := ih hv.2 ht r (by omega) t (by unfold Cut rest; split <;> omega)
      dsimp only at h₁
      omega

/-- e is the number of smaller old origins whose optimum does not grow. -/
def missed : Word → ℕ → ℕ
  | [], _ => 0
  | c :: w, d => missed w (rest d c) +
      if d ≤ c ∧ E (push w (rest d c)) (bump d c) = E w c then 1 else 0

theorem step_costs (hv : Valid w) (hd : d ≤ w.length) :
    I (push w d) = I w + missed w d ∧
    (d = 0 → missed w d = 0) ∧
    (last w < d → missed w d = w.length - d ∧ J (push w d) = J w) ∧
    (d ≤ last w → J (push w d) = J w + missed w d + d) := by
  induction w generalizing d with
  | nil => simp at hd; subst d; decide
  | cons c w ih =>
    have hh := H_push (List.cons_ne_nil _ _) hv hd
    rw [Valid] at hv
    by_cases hn : w = []
    · subst w
      simp at hv hd
      have hc : c = 0 := hv.1
      subst c
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      all_goals decide
    have ht := rest_le hv.1 hd
    have h₁ := ih hv.2 ht
    have cmp := step_cmp hn c d
    have h₂ := E_push hv.2 ht c hv.1 _ (cut_take d c)
    dsimp only at h₂
    have eq := balance w c
    have eq' := balance (push w (rest d c)) (bump d c)
    rw [push] at hh ⊢
    rw [I,I,J,J,missed,List.length_cons]
    have : d = 0 → rest d c = 0 := by simp [rest]; grind
    have hb : bump d c = c + (if d ≤ c then 1 else 0) := by unfold bump; split <;> omega
    have hr : rest d c = (if d ≤ c then d else d-1) := rfl
    by_cases hdc : d ≤ c <;> simp only [hdc, ↓reduceIte, true_and, false_and] at hb hr ⊢
    · split <;> split at hh <;> omega
    · split at hh <;> omega

end DPS
