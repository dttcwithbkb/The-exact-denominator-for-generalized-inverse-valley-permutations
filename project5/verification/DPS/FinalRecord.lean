module

public import DPS.AvoidSeries

@[expose] public section

namespace DPS
noncomputable section
open Finset
variable {u v w : Word} {d h r m n : ℕ}

def raw (h r : ℕ) (w : Word) : ℤ :=
  if w ≠ [] ∧ H w = h ∧ J w = r then 1 else 0
def family (h r : ℕ) := countAv (raw h r)
def selectH (h a : ℕ) : ℤ := if a = h then 1 else 0

theorem av_step (f g : Word → ℤ) (hd : d ≤ n)
    (hf : ∀ w, Valid w → w.length = n → ∀ c ≤ n,
      (if I (push w c) = 0 then f (push w c) else 0) =
        if c = d then (if I w = 0 then g w else 0) else 0) :
    ∑ w ∈ av (n+1), f w = ∑ w ∈ av n, g w := by
  rw [av,av,sum_filter,sum_filter,sum_push,sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · apply sum_congr rfl
    intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    rw [hf w hv hl d hd,ite_eq_left rfl]
  · intro c hc hcd
    apply sum_eq_zero
    intro w hw
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    rw [hf w hv hl c (Nat.le_of_lt_succ (mem_range.mp hc)),ite_eq_right hcd]

/-- An avoiding word ending in a descent can only have appended a minimum. -/
theorem family_rec (h r : ℕ) :
    B * family h r = ascentSeries h r + if h = 0 ∧ r = 0 then X else 0 := by
  rw [B,sub_mul,one_mul,sub_eq_iff_eq_add]
  ext n
  simp only [family,ascentSeries,countAv,map_add,PowerSeries.coeff_mk,
    apply_ite (PowerSeries.coeff n),map_zero,X,PowerSeries.coeff_X]
  cases n with
  | zero => rw [av_zero,sum_singleton,sum_singleton]; simp [raw,ends,rises]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    cases n with
    | zero =>
      rw [av_zero,show av 1 = {[0]} by decide,sum_singleton,sum_singleton,sum_singleton]
      simp [raw,ends,rises,show H [0] = 0 by rfl,show J [0] = 0 by rfl,eq_comm]
    | succ n =>
      simp only [Nat.succ_inj,Nat.succ_ne_zero,↓reduceIte,ite_self,add_zero]
      rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
      apply av_step (d:=n+1) _ _ le_rfl
      intro w hv hl c hc
      have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
      have hl' := last_lt w hn
      have hh : c ≤ w.length := by omega
      have hr := rises_push hn hv hh
      obtain ⟨hi,_,ha,_⟩ := step_costs hv hh
      by_cases he : c ≤ last w
      · simp [raw,ends,hr.mpr he,show c ≠ n+1 by omega]
      obtain ⟨hm,hj⟩ := ha (by omega)
      simp only [raw,ends,hr,he,false_and,↓reduceIte,sub_zero,H_push hn hv hh,hi,hm,hj,
        push_ne,ne_eq,not_false_eq_true,true_and,Nat.add_zero,hl]
      split_ifs <;> grind

/-- Remove the final maximum, leaving an arbitrary nonempty avoiding word. -/
theorem final_record (h r : ℕ) :
    ascentSeries (h+1) r = Nseries (selectH (h+1)) r + X * family h r := by
  ext n
  simp only [family,ascentSeries,Nseries,countAv,map_add,PowerSeries.coeff_mk,X]
  cases n with
  | zero => simp [av_zero,ends,earlier,rises]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    cases n with
    | zero =>
      rw [av_zero,show av 1 = {[0]} by decide,sum_singleton,sum_singleton,sum_singleton]
      simp [raw,ends,earlier,rises]
    | succ n =>
      rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
      apply av_step (d:=0) _ _ (Nat.zero_le _)
      intro w hv hl c hc
      have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
      have hh : c ≤ w.length := by omega
      have hr := rises_push hn hv hh
      obtain ⟨hi,hm,_,hj⟩ := step_costs hv hh
      by_cases he : c = 0
      · subst c
        simp [ends,earlier,raw,hr.mpr (Nat.zero_le _),last_push hv hh,
          H_push hn hv hh,hi,hm rfl,hj (Nat.zero_le _),hn]
      · simp only [ends,earlier,selectH,last_push hv hh,show 0 < c by omega,true_and,
          he,↓reduceIte]
        split_ifs <;> grind

theorem ascent_zero (r : ℕ) : ascentSeries 0 r = 0 := by
  ext n
  rw [ascentSeries,countAv,PowerSeries.coeff_mk,map_zero]
  apply sum_eq_zero
  intro w _
  apply ite_eq_right
  rintro ⟨a,b,_⟩
  exact (rise_height a).ne' b

theorem ascent_recurrence (h r : ℕ) :
    B * ascentSeries (h+1) r =
    B * Nseries (selectH (h+1)) r + X * (ascentSeries h r +
      if h = 0 ∧ r = 0 then X else 0) := by
  rw [final_record,mul_add,mul_left_comm B X,family_rec]

end
end DPS
