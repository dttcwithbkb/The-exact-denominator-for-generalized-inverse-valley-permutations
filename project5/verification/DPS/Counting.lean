module

public import DPS.Normalize
public import DPS.Costs

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {w : Word} {i j n t : ℕ}

/-- Indicator of the fixed joint class with last rank at least t (zero based). -/
def wt (i j t : ℕ) (w : Word) : ℤ :=
  if t ≤ rank w ∧ I w = i ∧ J w = j then 1 else 0
def cut (w : Word) : Prop := w.length = 1 ∨ (rises w = true ∧ 0 < last w)
instance (w : Word) : Decidable (cut w) := by unfold cut; infer_instance
def part (i j t : ℕ) (w : Word) : ℤ := if cut w then wt i j t w else 0
def enum (f : Word → ℤ) : S :=
  PowerSeries.mk (fun n => if n = 0 then 0 else ∑ w ∈ codes n, f w)
def W (i j t : ℕ) : S := enum (wt i j t)
def P (i j t : ℕ) : S := enum (part i j t)
def R (i j t : ℕ) : S := enum (fun w => if t ≤ w.length then wt i j 0 w else 0)

theorem coeff_enum (f : Word → ℤ) (n : ℕ) :
    PowerSeries.coeff n (enum f) = if n = 0 then 0 else ∑ w ∈ codes n, f w :=
  PowerSeries.coeff_mk _ _

def budget (i j k : ℕ) (w : Word) : ℤ :=
  if rises w = true ∧ I w ≤ i ∧ J w ≤ j then ways w (i-I w) (j-J w) k else 0

theorem budget_zero (hw : 2 ≤ w.length) :
    budget i j 0 w = part i j 0 w := by
  simp only [budget,ways,part,cut,wt,Done]
  split_ifs <;> grind

theorem budget_step (hw : 2 ≤ w.length) (i j k : ℕ) :
    budget i j (k+1) w = ∑ c ∈ range (w.length+1), budget i j k (c :: w) := by
  unfold budget
  rw [ways]
  split
  · apply sum_congr rfl
    intro c hc
    rw [rises_cons hw,I,J]
    simp only [Fits,Nat.sub_sub]
    split_ifs <;> grind
  · symm; apply sum_eq_zero
    intro c hc
    rw [rises_cons hw,I,J]
    split <;> grind

theorem cut_count (i j n : ℕ) :
    ∑ w ∈ codes (n+2), part i j 0 w = ways [1,0] i j n := by
  have aux (k m : ℕ) : ∑ w ∈ codes (m+2), budget i j k w =
      ∑ w ∈ codes 2, budget i j (k+m) w := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [show m+1+2 = m+2+1 by omega, sum_codes, sum_comm, ← Nat.add_assoc,
          show k+m+1 = k+1+m by omega,← ih]
      refine sum_congr rfl ?_
      intro w hw
      have := (mem_codes.mp hw).1
      rw [budget_step (by omega)]
      simp [this]
  have h := aux 0 n
  rw [Nat.zero_add] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro w hw
    have := (mem_codes.mp hw).1
    exact (budget_zero (by omega)).symm
  · rw [sum_codes,sum_range_succ,sum_range_one]
    have hz : codes 1 = {[0]} := by decide
    rw [hz,sum_singleton,sum_singleton]
    have a : I [1,0] = 0 := rfl
    have b : J [1,0] = 0 := rfl
    simp [budget,rises,a,b]

theorem P_eq (i j : ℕ) :
    P i j 0 = (if i = 0 ∧ j = 0 then X else 0) + X * (X * L [1,0] i j) := by
  ext n
  rw [P,coeff_enum,map_add,apply_ite (PowerSeries.coeff n)]
  cases n with
  | zero => simp [X]
  | succ n =>
    rw [X,PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero =>
      rw [show codes 1 = {[0]} by decide,sum_singleton]
      simp [part,cut,wt,PowerSeries.coeff_X,show I [0] = 0 by rfl,show J [0] = 0 by rfl]
      grind
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul,L,PowerSeries.coeff_mk]
      simp [cut_count,PowerSeries.coeff_X]

theorem P_cert (i j : ℕ) :
    ∃ u v, Cert (B^j * P i j 0) (2*i + max 1 (3*j)) u v ∧
      (i = 0 → 0 < u) ∧ (0 < j → 0 < v) := by
  rw [P_eq]
  by_cases hj : j = 0
  · subst j
    rw [left_vanish (by decide) (by rfl) (by decide)]
    simp only [pow_zero,one_mul,mul_zero,add_zero,and_true]
    split
    next hi => exact ⟨_,_,Cert.x.weaken (by omega),fun _ => by norm_num,by omega⟩
    next hi => exact ⟨_,_,Cert.zero,by omega,by omega⟩
  · have hj' : 0 < j := by omega
    obtain ⟨u,v,h,_,_,hp⟩ := prefix_bound i j hj'
    simp only [hj,and_false,↓reduceIte,zero_add]
    exact ⟨_,_,h.weaken (by omega),fun _ => (hp trivial).1,fun _ => (hp trivial).2⟩

end
end DPS
