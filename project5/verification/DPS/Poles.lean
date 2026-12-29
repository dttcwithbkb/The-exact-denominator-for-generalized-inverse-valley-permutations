module

public import DPS.CoreSeries

@[expose] public section

namespace DPS
noncomputable section
def num (i j : ℕ) : Poly := (exact_denominator i j).choose

theorem num_spec (i j : ℕ) :
    (den i j : S) * V i j = (num i j : S) ∧
    (num i j).natDegree ≤ 3*i + max 1 (3*j) ∧
    IsCoprime ((num i j).map (Int.castRingHom ℚ)) ((den i j).map (Int.castRingHom ℚ)) ∧
    0 < atQ (1/2) (num i j) ∧ (0 < j → 0 < (-1 : ℚ)^i * atQ 1 (num i j)) :=
  (exact_denominator i j).choose_spec

/-- Both values are of polynomials, with the remaining regular factor
divided out by a nonzero rational scalar. -/
theorem pole_numerators (i j : ℕ) :
    atQ (1/2) (num i j) = (1/2 : ℚ)^j * ((1/4 : ℚ)^i * gamma j) ∧
    (0 < j → atQ 1 (num i j) = (-1 : ℚ)^i * C i j) := by
  let u (m : ℕ) := atQ (1/2) (prefixNum m j)
  let v (m : ℕ) := atQ 1 (prefixNum m j)
  have step := fun m => ranked_step (j:=j) (u:=u) (v:=v) (fun a => prefix_cert a j) m
  have all (m : ℕ) : Ranked (u 0) m j := by
    induction m using Nat.strong_induction_on with
    | ind m ih => exact (step m ih).2
  obtain ⟨y,⟨p,he,_,ha,hb⟩,hy⟩ := (step i (fun m _ => all m)).1
  have hh := (num_spec i j).1
  rw [coe_den,V_eq] at hh
  have hp : p = num i j := Polynomial.coe_injective ℤ (he.trans hh)
  subst p
  constructor
  · rw [ha,top]; unfold u; rw [prefix_half]; ring
  · intro hj; rw [hb,hy hj]; unfold v; rw [prefix_one _ _ hj]

theorem pole_half (i j : ℕ) :
    atQ (1/2) (num i j) / (1 - 1/2 : ℚ)^j = (1/4 : ℚ)^i * gamma j ∧
    0 < (1/4 : ℚ)^i * gamma j := by
  have ha := (pole_numerators i j).1
  have h := (num_spec i j).2.2.2.1
  rw [ha] at h ⊢
  rw [show (1:ℚ)-1/2 = 1/2 by norm_num,mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨rfl,pos_of_mul_pos_right h (by positivity)⟩

theorem pole_one (i j : ℕ) (hj : 0 < j) :
    atQ 1 (num i j) / (1 - 2 : ℚ)^(i+1) = -(C i j : ℚ) ∧ 0 < C i j := by
  have ha := (pole_numerators i j).2 hj
  have h := (num_spec i j).2.2.2.2 hj
  rw [ha] at h ⊢
  constructor
  · rw [show (1:ℚ)-2 = -1 by norm_num,div_eq_iff (by positivity : (-1:ℚ)^(i+1) ≠ 0),pow_succ]
    ring
  · rw [← mul_assoc,← mul_pow] at h
    simpa using h

end
end DPS
