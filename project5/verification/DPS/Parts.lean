module

public import DPS.Residue

@[expose] public section

namespace DPS
noncomputable section
open Finset
/-- Add a partition, all of whose parts are at most b, to a class
with weight counts f. The recurrence removes one largest part. -/
def piles (f : ℕ → ℚ) (b i : ℕ) : ℚ :=
  f i + ∑ d ∈ range b, if h : d < i then piles f (d+1) (i-(d+1)) else 0
termination_by i
decreasing_by omega

theorem piles_zero (f : ℕ → ℚ) (i : ℕ) : piles f 0 i = f i := by
  rw [piles]; simp

theorem piles_eq (f : ℕ → ℚ) (b i : ℕ) :
    piles f b i = ∑ d ∈ range (min b i + 1), piles f d (i-d) := by
  rw [sum_range_succ',piles_zero,Nat.sub_zero,add_comm,piles]
  congr 1
  symm
  trans ∑ d ∈ range (min b i), if h : d < i then piles f (d+1) (i-(d+1)) else 0
  · apply sum_congr rfl
    intro d hd; rw [mem_range] at hd; rw [dite_eq_left (by omega)]
  · apply sum_subset (range_mono (min_le_left _ _))
    intro d hb hd
    rw [mem_range] at hb hd
    rw [dite_eq_right (by omega)]

def layers (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => f
  | r+1 => fun i => piles (layers f r) i i

variable {w : Word} {i j r c : ℕ}

theorem has_except {s : Finset ℕ} {F : ℕ → S} {u : ℕ → ℚ} {n a : ℕ}
    (hs : ∀ x < n, a+x ∈ s)
    (ht : ∀ x < n, Has (F (a+x)) (u x))
    (hz : ∀ c ∈ s, (c < a ∨ a+n ≤ c) → Has (F c) 0) :
    Has (∑ c ∈ s, F c) (∑ x ∈ range n, u x) := by
  let t := (range n).image (fun x => a+x)
  have hsub : t ⊆ s := by
    intro c hc; obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact hs x (mem_range.mp hx)
  let val (c : ℕ) := if c ∈ t then u (c-a) else 0
  have eq : ∑ c ∈ s, val c = ∑ x ∈ range n, u x := by
    rw [← sum_subset hsub (fun c _ h => by simp [val,h])]
    unfold t
    rw [sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h)]
    apply sum_congr rfl; intro x hx
    have : a+x ∈ t := mem_image.mpr ⟨x,hx,rfl⟩
    simp [val,this]
  rw [← eq]
  apply Has.sum
  intro c hc
  unfold val; split
  next hm =>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    simpa using ht x (mem_range.mp hx)
  next hm =>
    apply hz c hc
    by_contra! h
    exact hm (mem_image.mpr ⟨c-a,mem_range.mpr (by omega),by omega⟩)

def EndCounts (f : ℕ → ℚ) := ∀ (w : Word) (i : ℕ), 0 < H w → Canon w →
    last w = 0 → H w + 1 + i ≤ w.length → Has (L (0 :: w) i 0) (f i)

theorem first_layer {f : ℕ → ℚ} (endc : EndCounts f)
    (hw : 0 < H w) (hc : Canon w) (hl : last w = 0)
    (hn : H w + 1 + i ≤ w.length) : Has (B^1 * L w i (H w)) (f i) := by
  have hw' := List.ne_nil_of_length_pos (show 0 < w.length by omega)
  rw [residue_loop hw hc hl hn _ 0]
  apply Has.xmul
  have eq (c : ℕ) (hne : c ≠ H w) (hp : c ≠ 0) : nextL w i (H w) c = 0 := by
    unfold nextL; split
    next =>
      have ht : last (c :: w) = 0 := by simp [last_cons hw',hl,hp]
      apply left_vanish (List.cons_ne_nil _ _) ht
      have he := balance w c
      have hh : H (c :: w) = H w + if H w < c then 1 else 0 := by rw [H,inc,hc.1]
      split at hh <;> omega
    · rfl
  rw [sum_eq_single_of_mem 0 (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)]
  · have e : dj w 0 = H w := by simp [dj,H,inc]
    simp only [nextL,Fits,e,show di w 0 = 0 by simp [di],zero_le,le_refl,and_self,
      ↓reduceIte,Nat.sub_zero,Nat.sub_self,pow_zero,one_mul]
    exact endc w i hw hc hl hn
  · intro c hm hp; rw [eq c (mem_erase.mp hm).1 hp,mul_zero]

theorem residue_direct (hl : last w = 0) (i j r : ℕ) :
    B^r * L w i j = X * ∑ c ∈ range (w.length+1), B^r * nextL w i j c := by
  rw [left_eq]
  simp only [Done,hl,lt_self_iff_false,false_and,↓reduceIte,zero_add]
  rw [mul_left_comm,mul_sum]
end
end DPS
