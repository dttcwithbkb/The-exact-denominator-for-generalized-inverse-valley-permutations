module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Certificates for integer polynomials inside formal series. The two
evaluations are always of the finite polynomial, never of an infinite series. -/
namespace DPS
noncomputable section
open Finset
abbrev S := PowerSeries ℤ
abbrev Poly := Polynomial ℤ
def atQ (x : ℚ) : Poly →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) x
def X : S := PowerSeries.X
def A : S := 1 - 2 * X
def B : S := 1 - X

def Cert (f : S) (d : ℕ) (u v : ℚ) : Prop :=
  ∃ p : Poly, (p : S) = f ∧ p.natDegree ≤ d ∧ atQ (1/2) p = u ∧ atQ 1 p = v

variable {f g : S} {d e : ℕ} {u v a b : ℚ} {P Q : Prop}
theorem Cert.weaken (h : Cert f d u v) (hd : d ≤ e) : Cert f e u v := by
  obtain ⟨p,rfl,hp,hq⟩ := h
  exact ⟨p,rfl,hp.trans hd,hq⟩

theorem Cert.zero : Cert 0 d 0 0 := ⟨0,by simp,by simp,by simp,by simp⟩
theorem Cert.one : Cert 1 d 1 1 := ⟨1,by simp,by simp,by simp,by simp⟩
theorem Cert.x : Cert X 1 (1/2) 1 := by
  refine ⟨Polynomial.X, Polynomial.coe_X, by simp, ?_, ?_⟩ <;> simp [atQ]

theorem Cert.mul (h : Cert f d u v) (k : Cert g e a b) :
    Cert (f*g) (d+e) (u*a) (v*b) := by
  obtain ⟨p,rfl,hp,rfl,rfl⟩ := h
  obtain ⟨q,rfl,hq,rfl,rfl⟩ := k
  exact ⟨p*q, by simp, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq), by simp,by simp⟩

theorem Cert.add (h : Cert f d u v) (k : Cert g d a b) :
    Cert (f+g) d (u+a) (v+b) := by
  obtain ⟨p,rfl,hp,rfl,rfl⟩ := h
  obtain ⟨q,rfl,hq,rfl,rfl⟩ := k
  exact ⟨p+q, by simp, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), by simp,by simp⟩

theorem Cert.sub (h : Cert f d u v) (k : Cert g d a b) :
    Cert (f-g) d (u-a) (v-b) := by
  obtain ⟨p,rfl,hp,rfl,rfl⟩ := h
  obtain ⟨q,rfl,hq,rfl,rfl⟩ := k
  exact ⟨p-q, by simp, (Polynomial.natDegree_sub_le p q).trans (max_le hp hq), by simp,by simp⟩

theorem Cert.pow (h : Cert f 1 u v) (k : ℕ) : Cert (f^k) k (u^k) (v^k) := by
  obtain ⟨p,rfl,hp,rfl,rfl⟩ := h
  refine ⟨p^k, by simp, Polynomial.natDegree_pow_le.trans ?_, by simp,by simp⟩
  simpa using Nat.mul_le_mul_left k hp

theorem Cert.denA : Cert A 1 0 (-1) := by
  have h := Cert.one.sub (Cert.x.add Cert.x)
  norm_num at h
  simpa [A,two_mul] using h

theorem Cert.denB : Cert B 1 (1/2) 0 := by
  have h := Cert.one.sub Cert.x
  norm_num at h
  exact h

theorem Cert.sum {ι : Type} {s : Finset ι} {F : ι → S} {U V : ι → ℚ}
    (h : ∀ i ∈ s, Cert (F i) d (U i) (V i)) :
    Cert (∑ i ∈ s, F i) d (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cert.zero (d:=d))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Cert.finite (h : ∀ n > d, PowerSeries.coeff n f = 0) : ∃ u v, Cert f d u v := by
  refine ⟨_,_,PowerSeries.trunc (d+1) f,?_,Nat.le_of_lt_succ
    (PowerSeries.natDegree_trunc_lt f d), rfl,rfl⟩
  ext n
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · exact (h n (by omega)).symm

/-- Nonnegative values, with strict positivity under the specified condition. -/
def Pos (f : S) (d : ℕ) (P : Prop) := ∃ u v, Cert f d u v ∧ 0 ≤ u ∧ 0 ≤ v ∧
  (P → 0 < u ∧ 0 < v)

theorem Pos.weaken (h : Pos f d P) (hd : d ≤ e) (hp : Q → P) : Pos f e Q := by
  obtain ⟨u,v,cf,hu,hv,h⟩ := h
  exact ⟨_,_,cf.weaken hd,hu,hv,h ∘ hp⟩

theorem Pos.zero (h : ¬P) : Pos 0 d P :=
  ⟨_,_,Cert.zero,le_rfl,le_rfl,fun p => (h p).elim⟩

theorem Pos.one : Pos 1 d P :=
  ⟨_,_,Cert.one,by decide,by decide,fun _ => ⟨by decide,by decide⟩⟩

theorem Pos.xmul (h : Pos f d P) (hd : 1+d ≤ e) : Pos (X*f) e P := by
  obtain ⟨u,v,cf,hu,hv,h⟩ := h
  refine ⟨_,_,(Cert.x.mul cf).weaken hd,by positivity,by positivity,fun p => ?_⟩
  obtain ⟨ha,hb⟩ := h p
  constructor <;> positivity

theorem Pos.raise (h : Pos (B^d*f) e P) {d' e' : ℕ}
    (hd : d ≤ d') (he : d'-d+e ≤ e') (hp : Q → d = d' ∧ P) :
    Pos (B^d'*f) e' Q := by
  obtain ⟨u,v,cf,hu,hv,h⟩ := h
  have c := ((Cert.denB.pow (d'-d)).mul cf).weaken he
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hd] at c
  refine ⟨_,_,c,by positivity,by positivity,fun q => ?_⟩
  obtain ⟨rfl,p⟩ := hp q
  simpa using h p

theorem Pos.add (h : Pos f d P) (k : Pos g d Q) : Pos (f+g) d (P ∨ Q) := by
  obtain ⟨u,v,cf,hu,hv,h⟩ := h
  obtain ⟨a,b,cg,ha,hb,k⟩ := k
  refine ⟨_,_,cf.add cg,add_nonneg hu ha,add_nonneg hv hb,?_⟩
  rintro (p|q)
  · obtain ⟨h₁,h₂⟩ := h p
    constructor <;> positivity
  · obtain ⟨h₁,h₂⟩ := k q
    constructor <;> positivity

theorem Pos.sum {s : Finset ℕ} {F : ℕ → S} {p : ℕ → Prop}
    (h : ∀ i ∈ s, Pos (F i) d (p i)) (hp : P → ∃ i ∈ s, p i) :
    Pos (∑ i ∈ s, F i) d P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp; exact Pos.zero (by simpa using hp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have ht := ih (fun j hj => h j (mem_insert_of_mem hj)) (P:=∃ j ∈ s, p j) id
    apply ((h i (mem_insert_self ..)).add ht).weaken le_rfl
    intro hP
    obtain ⟨j,hj,hp'⟩ := hp hP
    rcases mem_insert.mp hj with rfl|hm
    · exact Or.inl hp'
    · exact Or.inr ⟨j,hm,hp'⟩
end
end DPS
