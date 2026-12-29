module

public import DPS.Statistics
public import DPS.Assembly

@[expose] public section

namespace DPS
open Finset
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}

def word (p : Perm n) : Word := List.ofFn (fun i => (p i).val)
@[simp] theorem length_word (p : Perm n) : (word p).length = n := List.length_ofFn

theorem nodup_word (p : Perm n) : (word p).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => p.injective (Fin.ext h))

theorem mem_word (p : Perm n) (a : ℕ) : a ∈ word p ↔ a < n := by
  rw [word,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact (p i).isLt
  · intro h
    exact ⟨p.symm ⟨a,h⟩,by simp⟩

theorem encode_inj {w v : Word} (h : w.Perm v) (he : encode w = encode v) : w = v := by
  induction w generalizing v with
  | nil => simpa using h.symm
  | cons x w ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      rw [encode,encode,List.cons.injEq] at he
      have hy : y ∈ x :: w := h.mem_iff.mpr List.mem_cons_self
      have hx : x ∈ y :: v := h.mem_iff.mp List.mem_cons_self
      have eq : x = y := by
        rcases lt_trichotomy x y with a|a|a
        · have e : G (x :: w) y = G (y :: v) y :=
            (h.filter (fun k => decide (y < k))).length_eq
          have := G_strict hy a
          rw [G_cons,G_cons] at e this
          split_ifs at * <;> omega
        · exact a
        · have e : G (x :: w) x = G (y :: v) x :=
            (h.filter (fun k => decide (x < k))).length_eq
          have := G_strict hx a
          rw [G_cons,G_cons] at e this
          split_ifs at * <;> omega
      subst y
      exact congrArg (List.cons x) (ih h.cons_inv he.2)

def code (p : Perm n) := encode (word p)
theorem code_inj : Function.Injective (code (n:=n)) := by
  intro p q he
  have h := (List.perm_ext_iff_of_nodup (nodup_word p) (nodup_word q)).mpr
    (fun a => by simp [mem_word])
  have e := List.ofFn_injective (encode_inj h he)
  exact Equiv.ext fun i => Fin.ext (congrFun e i)

theorem card_codes (n : ℕ) : (codes n).card = n.factorial := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes,card_image_of_injective,card_product,card_range,ih,Nat.factorial_succ]
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    simpa using h

/-- Every admissible code occurs once, including at length zero. -/
theorem all_codes (n : ℕ) :
    (univ : Finset (Perm n)).image code = codes n := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact mem_codes.mpr ⟨by simp [code],valid_encode _⟩
  · simp [card_image_of_injective _ code_inj,card_codes,Fintype.card_perm]

/-- The original counting problem, without the empty permutation. -/
def v (i j n : ℕ) := if n = 0 then 0 else
  #{p : Perm n | raj (word p) - inv (word p) = i ∧ raj (word p) - maj (word p) = j}

noncomputable def V (i j : ℕ) : S := PowerSeries.mk (fun n => (v i j n : ℤ))

theorem V_eq (i j : ℕ) : V i j = W i j 0 := by
  ext n
  rw [V,PowerSeries.coeff_mk,W,coeff_enum,v]
  by_cases h : n = 0
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h,← all_codes,sum_image code_inj.injOn,card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro p _
  have he := defect_sum (nodup_word p)
  unfold wt code
  split_ifs <;> grind
end DPS
