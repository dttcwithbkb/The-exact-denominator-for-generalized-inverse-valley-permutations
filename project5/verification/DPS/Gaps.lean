module

public import DPS.Parts
public import Mathlib.Data.List.InsertIdx

@[expose] public section

/-! Standardizing words of arbitrary coranks. A weakly increasing list
of gaps records the unused values among the ranks of the ordered letters. -/
namespace DPS
open List
def Sorted (g : Word) := g.Pairwise (· ≤ ·)
variable {g u v w : Word} {c d b x : ℕ}

theorem sorted_insert (hg : Sorted g) (a : ℕ) :
    ∃ c d, c ≤ g.length ∧ a = c+d ∧ Sorted (g.insertIdx c d) := by
  induction g generalizing a with
  | nil => exact ⟨0,a,le_rfl,by omega,by simp [Sorted]⟩
  | cons x g ih =>
    obtain ⟨hx,ht⟩ := pairwise_cons.mp hg
    by_cases h : a ≤ x
    · refine ⟨0,a,Nat.zero_le _,by omega,?_⟩
      rw [insertIdx_zero]
      exact pairwise_cons.mpr ⟨by simpa using And.intro h (fun y hy => h.trans (hx y hy)),hg⟩
    obtain ⟨c,d,hc,ha,hs⟩ := ih ht (a-1)
    refine ⟨c+1,d,by simp [hc],by omega,?_⟩
    rw [insertIdx_succ_cons]
    apply pairwise_cons.mpr
    refine ⟨?_,hs⟩
    intro y hy
    rcases eq_or_mem_of_mem_insertIdx hy with rfl|hmem
    · cases c with
      | zero => omega
      | succ c =>
        cases g with
        | nil => simp at hc
        | cons k g =>
          rw [length_cons] at hc
          rw [insertIdx_succ_cons] at hs
          exact (hx k mem_cons_self).trans ((pairwise_cons.mp hs).1 _ ((mem_insertIdx
            (show c ≤ g.length by omega)).mpr (Or.inl rfl)))
    · exact hx _ hmem

theorem sorted_unique (h : Sorted (g.insertIdx c d)) (hc : c ≤ g.length)
    (h' : Sorted (g.insertIdx b x)) (hb : b ≤ g.length) (he : c+d = b+x) : c = b := by
  have aux {i j t s : ℕ} (hi : i < j) (hj : j ≤ g.length)
      (h₁ : Sorted (g.insertIdx i t)) (h₂ : Sorted (g.insertIdx j s)) : t ≤ s := by
    have a : (g.insertIdx i t).length = g.length + 1 := by simp [length_insertIdx,show i ≤ g.length by omega]
    have a' : (g.insertIdx j s).length = g.length + 1 := by simp [length_insertIdx,hj]
    have ht := pairwise_iff_getElem.mp h₁ i (i+1) (by omega) (by omega) (by omega)
    have hs := pairwise_iff_getElem.mp h₂ i j (by omega) (by omega) hi
    rw [getElem_insertIdx_self,getElem_insertIdx_of_gt (by omega)] at ht
    rw [getElem_insertIdx_self,getElem_insertIdx_of_lt hi] at hs
    exact ht.trans hs
  rcases lt_trichotomy c b with e|e|e
  · have := aux e hb h h'; omega
  · exact e
  · have := aux e hc h' h; omega

inductive Decor : Word → Word → Word → Prop
  | nil : Decor [] [] []
  | cons {c d : ℕ} {u v g : Word} : Decor u v g → c ≤ g.length →
      Sorted (g.insertIdx c d) → Decor ((c+d) :: u) (c :: v) (g.insertIdx c d)

theorem Decor.spec (h : Decor u v g) :
    Valid v ∧ Sorted g ∧ v.length = g.length ∧ u.length = v.length := by
  induction h with
  | nil => exact ⟨trivial,by simp [Sorted],rfl,rfl⟩
  | cons h hc hs ih =>
    rw [Valid,length_cons,length_cons,length_insertIdx,ite_eq_left hc]
    exact ⟨⟨by omega,ih.1⟩,hs,by omega,by omega⟩

theorem decor_exists (u : Word) : ∃ v g, Decor u v g := by
  induction u with
  | nil => exact ⟨_,_,.nil⟩
  | cons a u ih =>
    obtain ⟨v,g,h⟩ := ih
    obtain ⟨c,d,hc,rfl,hs⟩ := sorted_insert h.spec.2.1 a
    exact ⟨_,_,.cons h hc hs⟩

theorem Decor.unique {v' g' : Word} (h : Decor u v g) (k : Decor u v' g') :
    v = v' ∧ g = g' := by
  induction u generalizing v g v' g' with
  | nil => cases h; cases k; exact ⟨rfl,rfl⟩
  | cons a u ih =>
    generalize ha : a = x at h k
    cases h with
    | @cons c d u v g h hc hs =>
      generalize he : c+d = y at k
      cases k with
      | @cons b e _ v' g' k hb ht =>
        obtain ⟨rfl,rfl⟩ := ih h k
        have := sorted_unique hs hc ht hb he
        have : d = e := by omega
        subst e; subst b; exact ⟨rfl,rfl⟩

def dress : Word → Word → Word
  | [], _ => []
  | c :: v, g => (c + g[c]?.getD 0) :: dress v (g.eraseIdx c)

theorem Decor.dress_eq (h : Decor u v g) : dress v g = u := by
  induction h with
  | nil => rfl
  | @cons c d u v g h hc hs ih =>
    rw [dress,eraseIdx_insertIdx_self,ih,getElem?_insertIdx]
    simp [hc]

theorem dress_decor (hv : Valid v) (hg : Sorted g) (hl : v.length = g.length) :
    Decor (dress v g) v g := by
  induction v generalizing g with
  | nil => simp at hl; have := List.eq_nil_of_length_eq_zero hl.symm; subst g; exact .nil
  | cons c v ih =>
    rw [length_cons] at hl
    rw [Valid] at hv
    have hc : c < g.length := by omega
    have he : (g.eraseIdx c).length = v.length := by rw [length_eraseIdx,ite_eq_left hc]; omega
    have h := ih hv.2 (hg.eraseIdx c) he.symm
    have ht : Sorted ((g.eraseIdx c).insertIdx c g[c]) := by rw [insertIdx_eraseIdx_getElem]; exact hg
    have hs := Decor.cons h (by omega : c ≤ (g.eraseIdx c).length) ht
    rw [insertIdx_eraseIdx_getElem] at hs
    simpa [dress,getElem?_eq_getElem hc] using hs
end DPS
