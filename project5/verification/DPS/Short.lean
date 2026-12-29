module

public import DPS.Recurrence

@[expose] public section

namespace DPS
noncomputable section
open Finset

/-- All prefixes satisfy the last-corank bound. -/
theorem cut_last {w : Word} (hv : Valid w) (hc : cut w) : last w ≤ J w := by
  rcases hc with hl|⟨hu,hd⟩
  · have := last_lt w (List.ne_nil_of_length_pos (by omega))
    omega
  have hh : 2 ≤ w.length := by
    match w with
    | [] | [_] => simp [rises] at hu
    | _ :: _ :: _ => simp
  have hn := List.ne_nil_of_length_pos (show 0 < w.length by omega)
  obtain ⟨u,hv',hl,he⟩ := push_onto hv hn
  have := last_lt w hn
  have h : last w ≤ u.length := by omega
  have ha := (rises_push (List.ne_nil_of_length_pos (by omega)) hv' h).mp (he.symm ▸ hu :
    rises (push u (last w)) = true)
  have hj := (step_costs hv' h).2.2.2 ha
  rw [he] at hj
  omega

theorem short_P (i j t : ℕ) :
    ∃ u v, Cert (P i j t - P i j 0) (j+t) u v := by
  apply Cert.finite
  intro n hn
  have h0 : n ≠ 0 := by omega
  rw [P,P,map_sub,coeff_enum,coeff_enum,ite_eq_right h0,ite_eq_right h0,sub_eq_zero]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hl,hv⟩ := mem_codes.mp hw
  unfold part
  split
  next hc =>
    have := cut_last hv hc
    unfold wt rank
    split_ifs <;> grind
  · rfl

theorem short_R (i j t : ℕ) :
    ∃ u v, Cert (R i j t - W i j 0) (t-1) u v := by
  apply Cert.finite
  intro n hn
  have h0 : n ≠ 0 := by omega
  rw [R,W,map_sub,coeff_enum,coeff_enum,ite_eq_right h0,ite_eq_right h0,sub_eq_zero]
  apply sum_congr rfl
  intro w hw
  have := (mem_codes.mp hw).1
  exact ite_eq_left (by omega)

def D (i j : ℕ) := 3*i + max 1 (3*j)
def N (i j : ℕ) (f : S) := A^(i+1) * B^j * f

/-- A correction term multiplied by the *whole* denominator vanishes at
one half and, for j positive, at one. -/
theorem correction {f : S} {d : ℕ} (i j : ℕ) (h : ∃ u v, Cert f d u v) :
    ∃ v, Cert (N i j f) (i+1+j+d) 0 v ∧ (0 < j → v = 0) := by
  obtain ⟨a,b,h⟩ := h
  have c := ((Cert.denA.pow (i+1)).mul (Cert.denB.pow j)).mul h
  simp only [zero_pow (Nat.succ_ne_zero i),zero_mul] at c
  exact ⟨_,c,fun hj => by simp [zero_pow hj.ne']⟩

theorem split_rank (i j t : ℕ) (ht : 0 < t) :
    N i j (W i j t) =
      A * (A^i * (B^j * P i j 0) + X * (A^i * B^j * paid i j t)) +
      X * N i j (W i j 0) +
      N i j (P i j t - P i j 0) + X * N i j (R i j t - W i j 0) := by
  rw [W_rec i j t,ite_eq_right ht.ne',add_zero]
  unfold N; ring

theorem split_zero (i j : ℕ) :
    N i j (W i j 0) = A^i * (B^j * P i j 0) + X * (A^i * B^j * paid i j 0) := by
  unfold N
  rw [pow_succ,mul_right_comm (A^i) A,mul_assoc,V_rec]
  ring

end
end DPS
