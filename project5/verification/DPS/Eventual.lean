module

public import DPS.PartialFractions

@[expose] public section

namespace DPS
noncomputable section
open Polynomial

theorem partial_fractions (i j : ℕ) (p : ℚ[X]) :
    ∃ r q : ℚ[X], p = r * (lin 1)^j + q * (lin 2)^(i+1) := by
  have h : IsCoprime (lin 2) (lin 1) :=
    coprime_linear (lin 2) 1 1 (by norm_num) (by norm_num [lin])
  obtain ⟨s,t,e⟩ := (show IsCoprime ((lin 2)^(i+1)) ((lin 1)^j) from h.pow)
  exact ⟨p*t,p*s,by rw [mul_assoc,mul_assoc,← mul_add,add_comm,e,mul_one]⟩

/-- Reducing the first numerator modulo its denominator bounds both
partial-fraction numerators, independently of the Bezout witnesses. -/
theorem bounded_fractions (i j : ℕ) (p : ℚ[X]) :
    ∃ r q : ℚ[X], p = r * (lin 1)^j + q * (lin 2)^(i+1) ∧
      r.natDegree ≤ i ∧ q.natDegree ≤ max p.natDegree (i+j) := by
  obtain ⟨r,q,he⟩ := partial_fractions i j p
  let a := (lin 2)^(i+1)
  let b := (lin 1)^j
  have ha : a.natDegree = i+1 := by
    rw [show a = (lin 2)^(i+1) from rfl,natDegree_pow,lin_degree (by norm_num),mul_one]
  have hb : b.natDegree = j := by
    rw [show b = (lin 1)^j from rfl,natDegree_pow,lin_degree (by norm_num),mul_one]
  have hn : a ≠ 0 := by intro hz; simp [hz] at ha
  have hr := natDegree_mod_lt r (show a.natDegree ≠ 0 by omega)
  have e : p = r % a * b + (q+(r/a)*b)*a := by
    have hd := EuclideanDomain.mod_add_div r a
    change p = r * b + q * a at he
    rw [he]
    calc
      _ = (r%a + a*(r/a)) * b + q * a := by rw [hd]
      _ = _ := by ring
  refine ⟨_,_,e,by omega,?_⟩
  apply (mul_degree_bound _ _ hn).trans
  rw [← sub_eq_of_eq_add' e]
  apply (natDegree_sub_le ..).trans
  exact max_le_max le_rfl (natDegree_mul_le.trans (by omega))

def overQ (p : Poly) := p.map (Int.castRingHom ℚ)
theorem overQ_eval (p : Poly) (x : ℚ) : (overQ p).eval x = atQ x p := eval_map _ _
theorem overQ_coe (p : Poly) :
    PowerSeries.map (Int.castRingHom ℚ) (p : S) = (overQ p : SQ) := by
  ext n; simp [overQ,Polynomial.coeff_coe]

theorem eventual_split (i j : ℕ) (r q : ℚ[X])
    (he : overQ (num i j) = r * (lin 1)^j + q * (lin 2)^(i+1)) :
    PowerSeries.map (Int.castRingHom ℚ) (V i j) =
      (r : SQ) * geom 2 (i+1) + (q : SQ) * geom 1 j := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (num_spec i j).1
  have hd : overQ (den i j) = lin 2 ^ (i+1) * lin 1 ^ j := by
    norm_num [overQ,den,lin,show Polynomial.C (2:ℚ) = 2 by exact map_ofNat _ _]
  rw [map_mul,overQ_coe,overQ_coe,hd,he] at h
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_add] at h
  let a := (lin 2 : SQ)^(i+1)
  let b := (lin 1 : SQ)^j
  have ha : a * geom 2 (i+1) = 1 := geom_cancel _ _
  have hb : b * geom 1 j = 1 := geom_cancel _ _
  let f := PowerSeries.map (Int.castRingHom ℚ) (V i j)
  change a * b * f = (r : SQ) * b + (q : SQ) * a at h
  calc
    f = (a * b * f) * (geom 2 (i+1) * geom 1 j) := by
      rw [show a*b*f*(geom 2 (i+1)*geom 1 j) = f * (a*geom 2 (i+1)) * (b*geom 1 j) by ring,
        ha,hb,mul_one,mul_one]
    _ = _ := by rw [h,add_mul]; congr 1
                · rw [← mul_assoc,mul_right_comm (r : SQ),mul_assoc,hb,mul_one]
                · rw [← mul_assoc,mul_assoc (q : SQ),ha,mul_one]

/-- Corollary 5.2 with both degrees and both leading coefficients. -/
theorem coeff_after_bound (i j : ℕ) :
    ∃ R Q : ℚ[X], R.natDegree = i ∧
      R.leadingCoeff = gamma j / (4^i * i.factorial) ∧
      (j = 0 → Q = 0) ∧
      (0 < j → Q.natDegree = j-1 ∧ Q.leadingCoeff = -(C i j : ℚ) / (j-1).factorial) ∧
      ∀ n > 3*i + max 1 (3*j), (v i j n : ℚ) = 2^n * R.eval (n:ℚ) + Q.eval (n:ℚ) := by
  obtain ⟨r,q,he,hrd,hqd⟩ := bounded_fractions i j (overQ (num i j))
  obtain ⟨R,hr,hc,hM⟩ := single_pole (a:=1/2) (b:=2) (by norm_num) (i+1) r
  obtain ⟨Q,hq,hd,hL⟩ := single_pole (a:=1) (b:=1) (by norm_num) j q
  have ha : r.eval (1/2) = (1/4 : ℚ)^i * gamma j := by
    have e := (pole_half i j).1
    rw [← overQ_eval,he] at e
    norm_num [eval_mul,eval_add,eval_pow,lin] at e
    simpa [mul_div_cancel_right₀] using e
  have hs : r.eval (1/2) ≠ 0 := by rw [ha]; exact (pole_half i j).2.ne'
  have hc' := hc (Nat.succ_pos i)
  rw [Nat.add_sub_cancel] at hc'
  have hh := exact_degree hr hc' (div_ne_zero hs (by positivity))
  refine ⟨R,Q,hh.1,?_,?_,?_,?_⟩
  · rw [hh.2,ha,div_pow,one_pow]; ring
  · intro hz
    ext d
    rw [hq d (by omega),coeff_zero]
  · intro hj
    have eq : q.eval 1 = -(C i j : ℚ) := by
      have e := (pole_one i j hj).1
      rw [← overQ_eval,he] at e
      norm_num [eval_mul,eval_add,eval_pow,lin,zero_pow hj.ne'] at e
      simpa using e
    have he' : Q.coeff (j-1) = -(C i j : ℚ) / (j-1).factorial := by rw [hd hj,eq]
    have hp := (pole_one i j hj).2
    apply exact_degree (fun d h => hq d (by omega)) he'
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  · intro n hn
    have hn' : (overQ (num i j)).natDegree ≤ 3*i + max 1 (3*j) :=
      natDegree_map_le.trans (num_spec i j).2.1
    have e := congrArg (PowerSeries.coeff n) (eventual_split i j r q he)
    rw [map_add,hM n (by omega),hL n (by omega),PowerSeries.coeff_map,V,
      PowerSeries.coeff_mk,one_pow,one_mul] at e
    simpa using e

theorem coeff_eventual (i j : ℕ) :
    ∃ R Q : ℚ[X], R.natDegree = i ∧
      R.leadingCoeff = gamma j / (4^i * i.factorial) ∧
      (j = 0 → Q = 0) ∧
      (0 < j → Q.natDegree = j-1 ∧ Q.leadingCoeff = -(C i j : ℚ) / (j-1).factorial) ∧
      ∃ M : ℕ, ∀ n > M, (v i j n : ℚ) = 2^n * R.eval (n:ℚ) + Q.eval (n:ℚ) := by
  obtain ⟨R,Q,hr,hc,hz,hq,he⟩ := coeff_after_bound i j
  exact ⟨R,Q,hr,hc,hz,hq,3*i + max 1 (3*j),he⟩

end
end DPS
