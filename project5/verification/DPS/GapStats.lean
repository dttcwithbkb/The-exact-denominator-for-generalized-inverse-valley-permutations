module

public import DPS.Gaps

@[expose] public section

namespace DPS
open List
variable {u v g : Word} {x c d r t : ℕ}

/-- In a word with unused ranks, the last entry need not have code 0.
H₀ therefore handles the terminal value separately. -/
def H₀ : Word → ℕ
  | [] | [_] => 0
  | c :: b :: w => H₀ (b :: w) + if b < c then 1 else 0
def J₀ : Word → ℕ
  | [] => 0
  | a :: w => J₀ w + (H₀ (a :: w) - E w a)

def Aligned (g : Word) (r t : ℕ) := r ≤ g.length ∧
  ∀ k (hk : k < g.length), (k < r ↔ k + g[k] < t)

theorem aligned_ins (hc : c ≤ g.length) (hs : Sorted (g.insertIdx c d)) :
    Aligned g c (c+d) := by
  refine ⟨hc,?_⟩
  intro k hk
  have hl : (g.insertIdx c d).length = g.length+1 := by simp [length_insertIdx,hc]
  by_cases h : k < c
  · have h' := pairwise_iff_getElem.mp hs k c (by omega) (by omega) h
    rw [getElem_insertIdx_self,getElem_insertIdx_of_lt h] at h'
    omega
  · have h' := pairwise_iff_getElem.mp hs c (k+1) (by omega) (by omega) (by omega)
    rw [getElem_insertIdx_self,getElem_insertIdx_of_gt (by omega)] at h'
    simp only [Nat.add_sub_cancel] at h'
    omega

theorem aligned_tail (hc : c ≤ g.length) (hs : Sorted (g.insertIdx c d)) (h : Aligned (g.insertIdx c d) r t) :
    (c < r ↔ c+d < t) ∧
    (c < r → Aligned g (r-1) (t-1)) ∧ (¬c < r → Aligned g r t) := by
  have hl : (g.insertIdx c d).length = g.length+1 := by simp [length_insertIdx,hc]
  have he := h.2 c (by omega)
  rw [getElem_insertIdx_self] at he
  have hr := h.1
  have e (k : ℕ) (hk : k < g.length) :
      (k < c → (k < r ↔ k+g[k] < t)) ∧
      (c ≤ k → (k+1 < r ↔ k+1+g[k] < t)) := by
    constructor
    · intro hkc
      have hh := h.2 k (by omega)
      rw [getElem_insertIdx_of_lt hkc] at hh; exact hh
    · intro hkc
      have hh := h.2 (k+1) (by omega)
      rw [getElem_insertIdx_of_gt (by omega)] at hh; exact hh
  refine ⟨he,?_,?_⟩
  · intro hcr
    refine ⟨by omega,?_⟩
    intro k hk
    have := e k hk
    have hcmp := (aligned_ins hc hs).2 k hk
    by_cases hh : k < c
    · omega
    · have := this.2 (by omega); omega
  · intro hcr
    refine ⟨by omega,?_⟩
    intro k hk
    have := e k hk
    have hcmp := (aligned_ins hc hs).2 k hk
    by_cases hh : k < c
    · exact this.1 hh
    · have := this.2 (by omega); omega


theorem Decor.opt (h : Decor u v g) (ha : Aligned g r t) : E u t = E v r := by
  induction h generalizing r t with
  | nil => rfl
  | cons h hc hs ih =>
    obtain ⟨he,ht,hf⟩ := aligned_tail hc hs ha
    rw [E,E,if_congr he.symm rfl rfl,ih (aligned_ins hc hs)]
    split
    next h => rw [ih (ht h)]
    next h => rw [ih (hf h)]

theorem Decor.cmp (h : Decor u v g) (hn : v ≠ []) (ha : Aligned g r t) :
    (first u < t ↔ first v < r) := by
  cases h with
  | nil => contradiction
  | cons _ hc hs => exact (aligned_tail hc hs ha).1.symm

theorem Decor.stats (h : Decor u v g) :
    H₀ u = H v ∧ J₀ u = J v ∧ I u = I v + g.sum := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons c d u v g h hc hs ih =>
    have ha := aligned_ins hc hs
    have ht : H₀ ((c+d) :: u) = H (c :: v) := by
      by_cases hv : v = []
      · have he := h.spec
        subst v
        have hu : u = [] := eq_nil_of_length_eq_zero he.2.2.2
        have : c = 0 := by simp at he; omega
        subst u c; rfl
      · have cmp := h.cmp hv ha
        have hn : u ≠ [] := by
          have := h.spec.2.2.2
          have := length_pos_iff.mpr hv
          exact ne_nil_of_length_pos (by omega)
        cases u with
        | nil => contradiction
        | cons b u =>
          rw [first_cons] at cmp
          rw [H₀,H,inc,ih.1,if_congr cmp rfl rfl]
    refine ⟨ht,?_,?_⟩
    · rw [J₀,J,dj,ht,h.opt ha,ih.2.1]
    · rw [I,I,ih.2.2,di,di,h.opt ha,sum_insertIdx hc (fun _ _ => Nat.add_comm _ _)]
      have := E_le v c
      omega
end DPS
