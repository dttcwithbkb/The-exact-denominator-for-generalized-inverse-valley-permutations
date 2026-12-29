module

public import DPS.Faithful
public import DPS.Eventual

@[expose] public section

namespace DPS
noncomputable section
open Finset

def markedList (g : ℕ) : Word → List Bool
  | [] => []
  | a :: w => decide (mark g (a :: w)) :: markedList (move g a) w

/-- Example 3.4. The list of Booleans is in position order. -/
theorem example_marks :
    let w := encode [8,4,3,5,2,1,6,7]
    let u := encode [6,2,3,1,4,5]
    markedList 0 w = [false,true,true,false,true,true,false,false] ∧
    shrink 0 w = u ∧ markedList 0 u = [false,true,false,true,false,false] ∧
    expand 0 u [1,1] = w ∧ slots 0 u = 2 ∧
    I u = 0 ∧ J u = 3 ∧ H u = 3 ∧ last u = 1 ∧ rises u = true := by
  decide

theorem example_piece :
    let u := encode [6,2,3,1,4,5]
    u ∈ cores 0 3 ∧ B^2 * fiber 0 u = X^6 := by
  let w := encode [8,4,3,5,2,1,6,7]
  have h : shrink 0 w ∈ cores 0 3 := (shrink_core (valid_encode _)).mpr (by decide +revert)
  have he : shrink 0 w = encode [6,2,3,1,4,5] := example_marks.2.1
  rw [he] at h
  obtain ⟨hv,hr,_⟩ := mem_cores.mp h
  have hf := fiber_series hr hv (Nat.zero_le _)
  rw [example_marks.2.2.2.2.1,length_encode] at hf
  exact ⟨h,hf⟩

/-- When J=0 only a singleton can be a cut. -/
theorem V_no_U (i : ℕ) : V i 0 = X * T 1 0 i := by
  ext n
  cases n with
  | zero => simp [V,v,X]
  | succ n =>
    rw [cut_count_all,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · rw [prefixSum,show codes 1 = {[0]} by decide,sum_singleton,X,
        PowerSeries.coeff_succ_X_mul,T,PowerSeries.coeff_mk]
      simp [start,cut,follow,show I [0] = 0 by rfl,show J [0] = 0 by rfl,rank]
    · intro p _ hp
      apply sum_eq_zero
      intro w hw
      obtain ⟨hl,hv⟩ := mem_codes.mp hw
      unfold start follow
      split
      next hc =>
        have := cut_last hv hc
        rcases hc with h|⟨_,h⟩
        · omega
        · exact ite_eq_right (by omega)
      · rfl

theorem V_zero_left (j : ℕ) : A * V 0 j = P 0 j 0 := by
  rw [V_eq,V_rec]; simp [paid]

theorem V00 : A * V 0 0 = X := by
  rw [V_no_U,mul_left_comm,T_free _ _ (by decide),mul_one]

theorem V10 : A^2 * V 1 0 = X^3 := by
  have he : T 1 0 1 = stable 0 1 := by
    rw [T_rec,T_stable (by decide : 1 < 1+1) 0,T_star (by decide : 1 < 1+1)
      (by decide : 1 ≤ 1)]
    simpa [tailPaid,stabPaid] using (stable_rec 0 1).symm
  have h : A * stable 0 1 = X * (X * stable 1 0) := by
    simpa [stabPaid] using stable_formula (by decide : 0 < 1) 0
  rw [V_no_U,he,mul_left_comm,pow_two,mul_assoc A,h,mul_left_comm A,mul_left_comm A,
    stable,T_free _ _ (by decide)]
  ring

theorem v10_coeff (n : ℕ) : v 1 0 (n+3) = (n+1)*2^n := by
  let f := PowerSeries.rescale (2:ℤ) (PowerSeries.invOneSubPow ℤ 2).val
  have hf : A^2*f = 1 := by
    have h := congrArg (PowerSeries.rescale (2:ℤ))
      (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ 0 2)
    norm_num [A,X,f,PowerSeries.rescale_X,PowerSeries.invOneSubPow_zero] at h ⊢
    exact h
  have he : V 1 0 = X^3*f := by rw [← V10,mul_right_comm,hf,one_mul]
  have e := congrArg (PowerSeries.coeff (n+3)) he
  rw [V,PowerSeries.coeff_mk,X,PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),
    Nat.add_sub_cancel] at e
  unfold f at e
  rw [PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk,Nat.choose_one_right] at e
  exact_mod_cast (by simpa [mul_comm,add_comm] using e :
    (v 1 0 (n+3) : ℤ) = ((n+1)*2^n : ℕ))

end
end DPS
