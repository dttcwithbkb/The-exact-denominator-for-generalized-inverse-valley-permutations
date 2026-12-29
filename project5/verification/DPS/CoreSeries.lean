module

public import DPS.Fibers
public import DPS.Main

@[expose] public section

namespace DPS
noncomputable section
open Finset
open scoped Classical
variable {w : Word} {i j n : ℕ}

def isCore (i j : ℕ) (w : Word) :=
  Valid w ∧ Reduced 0 w ∧ rises w = true ∧ 0 < last w ∧ I w = i ∧ J w = j
def cores (i j : ℕ) :=
  ((range (2*i+3*j+1)).biUnion codes).filter (isCore i j)
theorem mem_cores : w ∈ cores i j ↔ isCore i j w := by
  rw [cores,mem_filter,and_iff_right_of_imp]
  rintro ⟨hv,hr,hu,hl,hi,hj⟩
  have h := core_bound hv hr hu hl
  exact mem_biUnion.mpr ⟨w.length,mem_range.mpr (by omega),mem_codes.mpr ⟨rfl,hv⟩⟩

theorem shrink_core (hv : Valid w) :
    shrink 0 w ∈ cores i j ↔ rises w = true ∧ 0 < last w ∧ I w = i ∧ J w = j := by
  obtain ⟨ha,_,he⟩ := shrink_spec hv (Nat.zero_le _)
  simp only [mem_cores,isCore,ha,shrink_reduced,true_and,← he.up,← he.costI,← he.costJ]
  by_cases h : rises w = true
  · rw [he.fin h]
  · simp [h]

theorem prefix_series (i j : ℕ) (hj : 0 < j) :
    P i j 0 = ∑ v ∈ cores i j, fiber 0 v := by
  ext n
  rw [P,coeff_enum,map_sum]
  simp only [fiber,PowerSeries.coeff_mk]
  rw [sum_comm]
  have h (w : Word) (hw : w ∈ codes n) :
      ∑ v ∈ cores i j, indicator 0 v w = part i j 0 w := by
    obtain ⟨hl,hv⟩ := mem_codes.mp hw
    have hn : w.length = 1 → J w = 0 := by
      match w with
      | [] => simp
      | [c] =>
        have hc : c ≤ 0 := hv.1
        rw [Nat.eq_zero_of_le_zero hc]
        intro _; rfl
      | _ :: _ :: _ => simp
    simp only [indicator,sum_ite_eq,shrink_core hv,part,cut,wt,zero_le,true_and]
    split_ifs <;> grind
  rw [sum_congr rfl h]
  split
  next hz => subst n; rw [codes,sum_singleton]; simp [part,cut,rises]
  · rfl

def piece (j : ℕ) (w : Word) : Poly :=
  (1-Polynomial.X)^(j-slots 0 w) * Polynomial.X^w.length

def prefixNum (i j : ℕ) : Poly :=
  if j = 0 then (if i = 0 then Polynomial.X else 0)
  else ∑ w ∈ cores i j, piece j w

theorem core_slots (h : w ∈ cores i j) : slots 0 w ≤ j := by
  obtain ⟨hv,hr,hu,hl,_,hj⟩ := mem_cores.mp h
  exact (core_bound hv hr hu hl).1.trans_eq hj

theorem prefix_norm (i j : ℕ) : (prefixNum i j : S) = B^j * P i j 0 := by
  unfold prefixNum
  by_cases hj : j = 0
  · subst j
    rw [P_eq,left_vanish (by decide) rfl (by decide)]
    simp [apply_ite (fun p : Poly => (p : S)),X]
  rw [ite_eq_right hj,prefix_series i j (by omega),mul_sum]
  have aux (s : Finset Word) :
      (↑(∑ w ∈ s, piece j w) : S) = ∑ w ∈ s, (piece j w : S) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,Polynomial.coe_add,ih]
  rw [aux]
  apply sum_congr rfl
  intro w h
  have hs := core_slots h
  obtain ⟨hv,hr,_⟩ := mem_cores.mp h
  rw [piece,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,Polynomial.coe_sub,
      Polynomial.coe_one,Polynomial.coe_X]
  change B^(j-slots 0 w) * X^w.length = _
  rw [← fiber_series hr hv (Nat.zero_le _),← mul_assoc,← pow_add,Nat.sub_add_cancel hs]

def C (i j : ℕ) := #{w ∈ cores i j | slots 0 w = j}
def gamma (j : ℕ) : ℚ :=
  if j = 0 then 1/2 else ∑ w ∈ cores 0 j, (1/2 : ℚ)^(w.length - slots 0 w)

theorem atQ_X (x : ℚ) : atQ x Polynomial.X = x := by simp [atQ]
theorem prefix_one (i j : ℕ) (hj : 0 < j) : atQ 1 (prefixNum i j) = C i j := by
  rw [prefixNum,ite_eq_right hj.ne',map_sum,C,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro w h
  have := core_slots h
  simp only [piece,map_mul,map_pow,map_sub,map_one,atQ_X,sub_self,one_pow,mul_one]
  by_cases he : slots 0 w = j
  · simp [he]
  · simp [he,zero_pow (show j-slots 0 w ≠ 0 by omega)]

theorem prefix_half (j : ℕ) :
    atQ (1/2) (prefixNum 0 j) = (1/2 : ℚ)^j * gamma j := by
  by_cases hj : j = 0
  · simp [hj,prefixNum,gamma,atQ_X]
  rw [prefixNum,ite_eq_right hj,map_sum,gamma,ite_eq_right hj,mul_sum]
  apply sum_congr rfl
  intro w h
  have hs := core_slots h
  obtain ⟨hv,hr,hu,_⟩ := mem_cores.mp h
  have := core_stats hv hr hu
  simp only [piece,map_mul,map_pow,map_sub,map_one,atQ_X,
    show (1:ℚ)-1/2=1/2 by norm_num,← pow_add]
  congr 1
  omega

theorem prefix_cert (i j : ℕ) :
    Cert (B^j * P i j 0) (2*i + max 1 (3*j))
      (atQ (1/2) (prefixNum i j)) (atQ 1 (prefixNum i j)) := by
  obtain ⟨_,_,⟨p,hp,hd,_⟩,_⟩ := P_cert i j
  have h : prefixNum i j = p := Polynomial.coe_injective ℤ ((prefix_norm i j).trans hp.symm)
  exact ⟨_,prefix_norm i j,h.symm ▸ hd,rfl,rfl⟩
end
end DPS
