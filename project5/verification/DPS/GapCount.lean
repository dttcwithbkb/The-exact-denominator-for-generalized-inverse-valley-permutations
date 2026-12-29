module

public import DPS.Boundary

@[expose] public section

namespace DPS
noncomputable section
open Finset
open scoped Classical
variable {i k m : ℕ} {w v g : Word}

/-- Partitions with at most m parts, padded by zeroes and written in
increasing order. -/
def gaps (m k : ℕ) := (box k m).filter (fun g => Sorted g ∧ g.sum = k)
def gapNum (m k : ℕ) := ((gaps m k).card : ℚ)

theorem mem_gaps : g ∈ gaps m k ↔ g.length = m ∧ Sorted g ∧ g.sum = k := by
  rw [gaps,mem_filter,mem_box]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hl,hs,he⟩
    exact ⟨⟨hl,fun a ha => (List.single_le_sum (fun _ _ => Nat.zero_le _) a ha).trans_eq he⟩,hs,he⟩

def pairs (m i : ℕ) := (codes m ×ˢ box i m).filter fun p =>
  Sorted p.2 ∧ J p.1 = 0 ∧ m + I p.1 + p.2.sum = i

theorem mem_pairs : (v,g) ∈ pairs m i ↔
    v ∈ codes m ∧ g.length = m ∧ Sorted g ∧ J v = 0 ∧ m + I v + g.sum = i := by
  rw [pairs,mem_filter,mem_product,mem_box]
  dsimp only
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
  · rintro ⟨hv,hl,hs,hj,he⟩
    refine ⟨⟨hv,hl,?_⟩,hs,hj,he⟩
    intro a ha
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    omega

theorem decor_pair (h : (v,g) ∈ pairs m i) : Decor (dress v g) v g := by
  obtain ⟨hv,hl,hs,_⟩ := mem_pairs.mp h
  exact dress_decor (mem_codes.mp hv).2 hs ((mem_codes.mp hv).1.trans hl.symm)

theorem completion_pairs (i m : ℕ) : (completions i m [] : ℚ) = (pairs m i).card := by
  unfold completions
  simp only [List.append_nil,hit,sum_boole,Int.cast_natCast]
  congr 1
  symm
  apply card_bij (fun p _ => dress p.1 p.2)
  · rintro ⟨v,g⟩ hp
    have h := decor_pair hp
    obtain ⟨hv,hl,hs,hj,he⟩ := mem_pairs.mp hp
    have h₁ := h.stats
    have h₂ := h.spec
    have ec : cost (dress v g) = i := by unfold cost; omega
    exact mem_filter.mpr ⟨mem_box.mpr ⟨by dsimp; omega,
      fun a ha => (digit_le _ a ha).trans_eq ec⟩,ec,by dsimp; omega⟩
  · rintro ⟨v,g⟩ hp ⟨a,b⟩ hq e
    have h := decor_pair hp
    change dress v g = dress a b at e
    rw [e] at h
    exact Prod.ext (h.unique (decor_pair hq)).1 (h.unique (decor_pair hq)).2
  · intro u hu
    obtain ⟨hm,he,hj⟩ := mem_filter.mp hu
    have hl := (mem_box.mp hm).1
    obtain ⟨v,g,h⟩ := decor_exists u
    have h₁ := h.stats
    have h₂ := h.spec
    unfold cost at he
    exact ⟨(v,g),mem_pairs.mpr ⟨mem_codes.mpr ⟨by omega,h₂.1⟩,by omega,
      h₂.2.1,by omega,by omega⟩,h.dress_eq⟩

theorem completion_sum (i m : ℕ) : (completions i m [] : ℚ) =
    ∑ v ∈ codes m, if J v = 0 ∧ m + I v ≤ i then gapNum m (i-(m+I v)) else 0 := by
  rw [completion_pairs,pairs,card_filter,Nat.cast_sum,sum_product]
  refine sum_congr rfl ?_
  intro v _
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_boole]
  split
  next h =>
    unfold gapNum
    congr 2
    ext g
    rw [mem_filter,mem_box,mem_gaps]
    constructor
    · rintro ⟨⟨hl,_⟩,hs,_,he⟩
      exact ⟨hl,hs,by omega⟩
    · rintro ⟨hl,hs,he⟩
      refine ⟨⟨hl,?_⟩,hs,h.1,by omega⟩
      intro a ha
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
      omega
  next h =>
    have e : ∀ g : Word, ¬ (Sorted g ∧ J v = 0 ∧ m + I v + g.sum = i) := by
      intro g hg; exact h ⟨hg.2.1,by omega⟩
    simp [e]

def raiseG (g : Word) := g.map Nat.succ
theorem raise_sum (g : Word) : (raiseG g).sum = g.sum + g.length := by
  induction g with
  | nil => rfl
  | cons c g ih => simp [raiseG] at ih ⊢; omega

theorem gap_step (m k : ℕ) :
    gapNum (m+1) k = gapNum m k +
      (if m+1 ≤ k then gapNum (m+1) (k-(m+1)) else 0) := by
  let s := gaps (m+1) k
  have h₀ : (s.filter (fun g => 0 ∈ g)).card = (gaps m k).card := by
    symm
    apply card_bij (fun g _ => 0 :: g)
    · intro g hg
      obtain ⟨hl,hs,he⟩ := mem_gaps.mp hg
      exact mem_filter.mpr ⟨mem_gaps.mpr ⟨by simp [hl],
        List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,hs⟩,by simp [he]⟩,List.mem_cons_self⟩
    · intros; simp_all
    · intro g hg
      obtain ⟨ha,hb⟩ := mem_filter.mp hg
      obtain ⟨hl,hs,he⟩ := mem_gaps.mp ha
      cases g with
      | nil => contradiction
      | cons c g =>
        have hc : c = 0 := by
          rcases List.mem_cons.mp hb with e|e
          · exact e.symm
          · exact Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hs).1 0 e)
        subst c
        simp at hl he
        exact ⟨g,mem_gaps.mpr ⟨hl,(List.pairwise_cons.mp hs).2,he⟩,rfl⟩
  have peel (g : Word) (hg : g ∈ s.filter (fun g => 0 ∉ g)) :
      m+1 ≤ k ∧ ∃ a ∈ gaps (m+1) (k-(m+1)), raiseG a = g := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hg
    obtain ⟨hl,hs,he⟩ := mem_gaps.mp ha
    let a := g.map Nat.pred
    have ee : raiseG a = g := by
      rw [raiseG,show a = g.map Nat.pred from rfl,List.map_map]
      exact List.map_congr_left (g:=id) (fun x hx => by
        have : x ≠ 0 := by rintro rfl; contradiction
        simp; omega) |>.trans (List.map_id g)
    have hh := raise_sum a
    rw [ee] at hh
    have hlen : a.length = m+1 := by simp [a,hl]
    refine ⟨by omega,a,mem_gaps.mpr ⟨hlen,?_,by omega⟩,ee⟩
    rw [← ee] at hs; simpa [Sorted,raiseG,List.pairwise_map] using hs
  have h₁ : ((s.filter (fun g => 0 ∉ g)).card : ℚ) =
      if m+1 ≤ k then gapNum (m+1) (k-(m+1)) else 0 := by
    split
    next hh =>
      unfold gapNum
      congr 1
      symm
      apply card_bij (fun a _ => raiseG a)
      · intro a ha
        obtain ⟨hl,hs,he⟩ := mem_gaps.mp ha
        exact mem_filter.mpr ⟨mem_gaps.mpr ⟨by simp [raiseG,hl],
          by simpa [Sorted,raiseG,List.pairwise_map] using hs,
          by rw [raise_sum]; omega⟩,by simp [raiseG]⟩
      · intro a _ b _ h
        simpa [raiseG,List.map_map,Function.comp_def] using congrArg (List.map Nat.pred) h
      · intro g hg; obtain ⟨a,ha,e⟩ := (peel g hg).2; exact ⟨a,ha,e⟩
    next hh =>
      have e : s.filter (fun g => 0 ∉ g) = ∅ := by
        exact eq_empty_of_forall_notMem (fun g hg => hh (peel g hg).1)
      simp [e]
  rw [← h₁]
  unfold gapNum
  rw [← h₀,← Nat.cast_add,card_filter_add_card_filter_not]
end
end DPS
