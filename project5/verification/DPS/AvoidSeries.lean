module

public import DPS.Maximum

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {u v w : Word} {h r m n : ℕ}


theorem nonrecord_maximum (hu : Valid u) (v : Word) :
    rises (push u 0 ++ v) = true ∧ 0 < last (push u 0 ++ v) ↔ rises v = true := by
  cases v with
  | nil => simp [last_push hu (Nat.zero_le _),rises]
  | cons c v =>
    induction u with
    | nil =>
      rw [show push [] 0 ++ c :: v = 0 :: c :: v by rfl,
        last_cons (List.cons_ne_nil _ _),ite_eq_left (Nat.zero_le _)]
      cases v with
      | nil => simp [rises]
      | cons => simp [rises]
    | cons a u ih =>
      have hp : 2 ≤ (push u 0 ++ c :: v).length := by simp; omega
      rw [push,show rest 0 a = 0 by simp [rest],List.cons_append,rises_cons hp,
        last_cons (List.ne_nil_of_length_pos (by omega))]
      have e := ih hu.2
      have hl : 0 < last (push u 0 ++ c :: v) := by
        clear e ih hu hp
        induction u with
        | nil => simp [push,last_cons (List.cons_ne_nil _ _)]
        | cons a u ih =>
          rw [push,show rest 0 a = 0 by simp [rest],List.cons_append,
            last_cons (by simp)]
          omega
      grind

def countAv (f : Word → ℤ) : S :=
  PowerSeries.mk fun n => ∑ w ∈ av n, f w

def ends (h r : ℕ) (v : Word) : ℤ :=
  if rises v = true ∧ H v = h ∧ J v = r then 1 else 0

/-- The W of section 7. W itself is reserved for the rank counts. -/
def ascentSeries (h r : ℕ) : S := countAv (ends h r)
def earlier (q : ℕ → ℤ) (j : ℕ) (w : Word) : ℤ :=
  if rises w = true ∧ 0 < last w ∧ J w = j then q (H w) else 0
def Nseries (q : ℕ → ℤ) (j : ℕ) : S := countAv (earlier q j)
def above (u : Word) := H u + if u = [] then 0 else 1
def summand (q : ℕ → ℤ) (j m : ℕ) (u : Word) (h : ℕ) :=
  if 0 < h ∧ J u + (m+1)*h ≤ j then
    PowerSeries.C (q (above u + h)) * ascentSeries h (j-(J u + (m+1)*h)) else 0

theorem av_zero : av 0 = {[]} := by simp [av,codes,I]

theorem coeff_summand (q : ℕ → ℤ) (j m n : ℕ) (hu : u ∈ av m) :
    PowerSeries.coeff n (∑ h ∈ range (j+1), summand q j m u h) =
      ∑ v ∈ av n, earlier q j (push u 0 ++ v) := by
  obtain ⟨rfl,hv,_⟩ := mem_av.mp hu
  have iz (P : Prop) [Decidable P] (f : Word → ℤ) :
      (if P then ∑ v ∈ av n, f v else 0) = ∑ v ∈ av n, if P then f v else 0 := by
    split <;> simp_all
  simp only [map_sum,summand,apply_ite (PowerSeries.coeff n),map_zero,
    PowerSeries.coeff_C_mul,ascentSeries,countAv,PowerSeries.coeff_mk,mul_sum,iz]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have he := (maximum_stats hv v).2
  simp only [earlier,← and_assoc,nonrecord_maximum hv,he.1,he.2]
  by_cases hc : rises v = true ∧ J u + J v + (u.length+1)*H v = j
  · have hm : H v ≤ (u.length+1)*H v := by rw [Nat.succ_mul]; omega
    have hp := rise_height hc.1
    rw [sum_eq_single_of_mem (H v) (mem_range.mpr (by omega)),ite_eq_left hc,
      ite_eq_left (by omega),ends,ite_eq_left ⟨hc.1,rfl,by omega⟩,mul_one,above]
    intro h _ hh
    simp [ends,Ne.symm hh]
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro h _
    by_cases heq : h = H v
    · subst h
      split
      next fit =>
        rw [ends,ite_eq_right (by
          rintro ⟨ha,_,hb⟩
          exact hc ⟨ha,by omega⟩),mul_zero]
      · rfl
    · simp [ends,Ne.symm heq]

/-- Equation (8), refined by an arbitrary weight on the total ascent count.
Here m=t-1. The outer truncation follows from h being positive. -/
theorem earlier_sum (q : ℕ → ℤ) (j : ℕ) :
    Nseries q j = ∑ m ∈ range j, X^(m+1) *
      (∑ u ∈ av m, ∑ h ∈ range (j+1), summand q j m u h) := by
  ext n
  rw [Nseries,countAv,PowerSeries.coeff_mk,map_sum]
  cases n with
  | zero => simp [av_zero,earlier,rises,X,PowerSeries.coeff_X_pow_mul']
  | succ n =>
    rw [av_sum]
    let g (m : ℕ) := ∑ u ∈ av m, ∑ v ∈ av (n-m), earlier q j (push u 0 ++ v)
    trans ∑ m ∈ range (min (n+1) j), g m
    · symm
      apply sum_subset (range_mono (min_le_left ..))
      intro m hm hn
      rw [mem_range] at hm hn
      apply sum_eq_zero
      intro u hu
      obtain ⟨hl,hv,_⟩ := mem_av.mp hu
      apply sum_eq_zero
      intro v _
      simp only [earlier,← and_assoc,nonrecord_maximum hv,(maximum_stats hv v).2.1,hl]
      apply ite_eq_right
      rintro ⟨ha,hj⟩
      have := Nat.mul_le_mul_left (m+1) (rise_height ha)
      omega
    · rw [← sum_subset (range_mono (min_le_right (n+1) j))
        (f:=fun m => PowerSeries.coeff (n+1) (X^(m+1) *
          (∑ u ∈ av m, ∑ h ∈ range (j+1), summand q j m u h))) (by
            intro m hm hn; rw [mem_range] at hm hn
            rw [X,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)])]
      apply sum_congr rfl
      intro m hm
      rw [mem_range] at hm
      rw [X,PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),Nat.succ_sub_succ_eq_sub,map_sum]
      exact sum_congr rfl fun _ hu => (coeff_summand q j m _ hu).symm

theorem P_earlier {j : ℕ} (hj : 0 < j) : P 0 j 0 = Nseries (fun _ => 1) j := by
  ext n
  rw [P,coeff_enum,Nseries,countAv,PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · rw [hn,av_zero,sum_singleton]; rfl
  rw [ite_eq_right hn,av,sum_filter]
  apply sum_congr rfl
  intro w hw
  have hl : w.length = 1 → J w = 0 := by
    intro h
    have hm : w ∈ codes 1 := mem_codes.mpr ⟨h,(mem_codes.mp hw).2⟩
    rw [show codes 1 = {[0]} by decide,mem_singleton] at hm
    subst w; rfl
  unfold part cut wt earlier
  split_ifs <;> grind

theorem maximum_formula {j : ℕ} (hj : 0 < j) :
    P 0 j 0 = ∑ m ∈ range j, X^(m+1) *
      (∑ u ∈ av m, ∑ h ∈ range (j+1), summand (fun _ => 1) j m u h) := by
  rw [P_earlier hj,earlier_sum]

end
end DPS
