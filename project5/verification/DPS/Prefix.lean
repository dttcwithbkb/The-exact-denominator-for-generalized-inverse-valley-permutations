module

public import DPS.Terminal

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j c z : ℕ}

/-- One unit of extra length for a noncanonical state. -/
def slack (w : Word) := if first w = H w then 0 else 1
def gap (w : Word) (i : ℕ) := H w + 1 + i - w.length
def bd (w : Word) (i j : ℕ) := i + j + 2 * (j-H w) + gap w i + slack w
def poles (w : Word) (j : ℕ) := j - H w + 1

/-- z = 1 means that one copy of B will be used to remove a self-loop. -/
def LoopAt (w : Word) (i z : ℕ) :=
  z ≤ 1 ∧ (z = 1 ↔ first w = H w ∧ H w + 1 + i ≤ w.length)

def Pick (w : Word) (j z c : ℕ) := Canon w ∧
  ((z = 0 ∧ c = H w) ∨ (z = 1 ∧ H w < j ∧ c = H w + 1) ∨
   (z = 1 ∧ H w = j ∧ c = 0))

theorem good_bounds (hg : Good w) (hj : H w ≤ j) (hz : LoopAt w i z)
    (hs : z = 1 → c ≠ H w) (hh : H (c :: w) ≤ j) (h : Good (c :: w)) (hf : Fits w i j c) :
    poles (c :: w) j ≤ poles w j - z ∧
    poles w j - z - poles (c :: w) j + bd (c :: w) (i-di w c) j ≤ bd w i j - 1 := by
  have h₁ := good_cost h
  have h₂ := hf.1
  have h₃ := hg.1
  have h₄ := h_bounds w c
  have h₅ : H (c :: w) = H w ↔ c ≤ first w := by
    rw [H,inc]; split <;> omega
  have h₆ : slack (c :: w) ≤ 1 ∧ (slack (c :: w) = 0 ↔ c = H (c :: w)) := by
    unfold slack; rw [first_cons]; split <;> omega
  have h₇ : (slack w = 0 ↔ first w = H w) := by unfold slack; split <;> omega
  unfold LoopAt at hz
  unfold poles bd gap
  rw [List.length_cons]
  by_cases ha : H w < H (c :: w)
  · omega
  · by_cases he : c = H w <;> omega

theorem bad_bounds (hj : H w ≤ j) (hz : LoopAt w i z)
    (h : ¬Good (c :: w)) (hf : Fits w i j c) :
    poles w j - z + (i-di w c + (j-dj w c)) ≤ bd w i j - 1 := by
  have paid : 0 < di w c + dj w c := by
    by_contra! he
    have := balance w c
    have ec : H (c :: w) = c := by omega
    apply h
    rw [Good,first_cons,ec,E,ite_eq_right (by omega)]
    omega
  have spare : 0 < z + gap w i + slack w := by
    unfold LoopAt at hz
    unfold slack gap
    split <;> omega
  unfold Fits at hf
  unfold poles bd
  omega

theorem pick_info (hw : w ≠ []) (hh : 0 < H w) (hz : LoopAt w i z)
    (hj : H w ≤ j) (hp : Pick w j z c) :
    Fits w i j c ∧
    ((Good (c :: w) ∧ Canon (c :: w) ∧ H (c :: w) ≤ j ∧
       poles (c :: w) j = poles w j - z) ∨
     (¬Good (c :: w) ∧ poles w j - z = 0 ∧ Ready (c :: w) (i-di w c) (j-dj w c))) := by
  obtain ⟨hc,hp⟩ := hp
  by_cases h : c = 0
  · subst c
    have eq : j = H w ∧ z = 1 := by omega
    have ha : H (0 :: w) = H w := by simp [H,inc]
    have a : di w 0 = 0 := by simp [di]
    have b : dj w 0 = j := by simp [dj,ha,eq.1]
    refine ⟨by simp [Fits,a,b],Or.inr ⟨?_,by simp [poles,eq.1,eq.2],?_⟩⟩
    · simp [Good,ha,hh.ne']
    · rw [a,b,Nat.sub_zero,Nat.sub_self]
      exact exit_ready hw hc hh ((hz.2.mp eq.2).2)
  obtain ⟨ha,cc,a,b⟩ := canon_up (c:=c) hw hc (by omega) (by omega)
  refine ⟨by simp [Fits,a,b],Or.inl ⟨canon_next hw hc (by omega),cc,?_,?_⟩⟩
  · omega
  · unfold poles; omega

end
end DPS
