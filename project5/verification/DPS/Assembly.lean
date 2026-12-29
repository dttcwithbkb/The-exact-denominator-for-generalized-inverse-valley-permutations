module

public import DPS.Short

@[expose] public section

namespace DPS
noncomputable section
open Finset

/-- At j=0 we do not need a specified value at 1. -/
def K (j : ℕ) (f : S) (d : ℕ) (a b : ℚ) :=
  ∃ y, Cert f d a y ∧ (0 < j → y = b)

variable {i j t d e : ℕ} {f g : S} {a b c r : ℚ}
theorem K.weaken (h : K j f d a b) (hd : d ≤ e) : K j f e a b := by
  obtain ⟨_,k,v⟩ := h
  exact ⟨_,k.weaken hd,v⟩
theorem K.add (h : K j f d a b) (l : K j g d c r) : K j (f+g) d (a+c) (b+r) := by
  obtain ⟨_,k,v⟩ := h
  obtain ⟨_,m,w⟩ := l
  exact ⟨_,k.add m,fun p => by rw [v p,w p]⟩
theorem K.mul (h : K j f d a b) (l : Cert g e c r) : K j (g*f) (e+d) (c*a) (r*b) := by
  obtain ⟨_,k,v⟩ := h
  exact ⟨_,l.mul k,fun p => by rw [v p]⟩
theorem K.zero : K j 0 d 0 0 := ⟨_,Cert.zero,fun _ => rfl⟩
theorem K.sum {F : ℕ → S} {U : ℕ → ℚ} {s : Finset ℕ}
    (h : ∀ k ∈ s, K j (F k) d (U k) 0) : K j (∑ k ∈ s, F k) d (∑ k ∈ s, U k) 0 := by
  induction s using Finset.induction_on with
  | empty => simp; exact K.zero
  | @insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk]
    simpa using (h k (mem_insert_self ..)).add (ih fun m hm => h m (mem_insert_of_mem hm))

def top (a : ℚ) (i : ℕ) := a * (1/4 : ℚ)^i

def Ranked (a : ℚ) (i j : ℕ) :=
  ∀ t, 0 < t → K j (N i j (W i j t)) (D i j + t + 1) (1/2 * top a i) 0

theorem paid_cert (a : ℚ) (i j t : ℕ) (ih : ∀ m < i, Ranked a m j) :
    K j (X * (A^i * B^j * paid i j t)) (D i j)
      (if i = 0 ∨ 1 < t then 0 else top a i) 0 := by
  let U (k : ℕ) : ℚ := if k = 0 ∧ t ≤ 1 then top a i else 0
  let F (k : ℕ) := X * (A^i * B^j * (if t ≤ k+1 then W (i-(k+1)) j (k+1) else 0))
  have each (k : ℕ) (hk : k ∈ range i) : K j (F k) (D i j) (U k) 0 := by
    rw [mem_range] at hk
    by_cases ht : t ≤ k+1
    · have l := ih (i-(k+1)) (by omega) (k+1) (by omega)
      have q := ((l.mul (Cert.denA.pow k)).mul Cert.x).weaken
        (show 1 + (k + (D (i-(k+1)) j + (k+1) + 1)) ≤ D i j by unfold D; omega)
      have he : F k = X * (A^k * N (i-(k+1)) j (W (i-(k+1)) j (k+1))) := by
        unfold F N
        rw [ite_eq_left ht,← mul_assoc (A^k),← mul_assoc (A^k),← pow_add,
          show k + (i-(k+1)+1) = i by omega]
      rw [he]
      simp only [mul_zero] at q
      suffices U k = 1/2 * (0^k * (1/2 * top a (i-(k+1)))) by rw [this]; exact q
      by_cases hk0 : k = 0
      · subst k
        cases i with
        | zero => omega
        | succ i => simp [U,ht,top,pow_succ]; ring
      · simp [U,hk0,zero_pow hk0]
    · simp only [F,ite_eq_right ht,mul_zero,U,show ¬(k=0 ∧ t ≤ 1) by omega]
      exact K.zero
  have h := K.sum each
  have su : ∑ k ∈ range i, U k = if i = 0 ∨ 1 < t then 0 else top a i := by
    cases i with
    | zero => simp
    | succ i =>
      rw [sum_range_succ']
      simp [U]
      split_ifs <;> first | rfl | omega
  rw [su] at h
  unfold paid
  simp only [mul_sum]
  exact h

def mainPart (i j t : ℕ) :=
  A^i * (B^j * P i j 0) + X * (A^i * B^j * paid i j t)

theorem main_cert {u v : ℕ → ℚ}
    (hp : ∀ i, Cert (B^j * P i j 0) (2*i + max 1 (3*j)) (u i) (v i))
    (i t : ℕ) (ih : ∀ m < i, Ranked (u 0) m j) :
    K j (mainPart i j t) (D i j) (if 0 < i ∧ 1 < t then 0 else top (u 0) i)
      ((-1)^i * v i) := by
  have h₁ : K j (A^i * (B^j * P i j 0)) (D i j) (0^i * u i) ((-1)^i * v i) :=
    ⟨_,((Cert.denA.pow i).mul (hp i)).weaken (by unfold D; omega),fun _ => rfl⟩
  have h := h₁.add (paid_cert (u 0) i j t ih)
  by_cases hi : i = 0
  · subst i; simpa [mainPart,top] using h
  · simpa [mainPart,hi,zero_pow hi,show 0 < i by omega] using h

theorem ranked_step {u v : ℕ → ℚ}
    (hp : ∀ i, Cert (B^j * P i j 0) (2*i + max 1 (3*j)) (u i) (v i))
    (i : ℕ) (ih : ∀ m < i, Ranked (u 0) m j) :
    K j (N i j (W i j 0)) (D i j) (top (u 0) i) ((-1)^i * v i) ∧ Ranked (u 0) i j := by
  have h : K j (N i j (W i j 0)) (D i j) (top (u 0) i) ((-1)^i * v i) := by
    rw [split_zero]; simpa [mainPart] using main_cert hp i 0 ih
  refine ⟨h,?_⟩
  intro t ht
  let m := D i j + t + 1
  have h₁ := ((main_cert hp i t ih).mul Cert.denA).weaken (e:=m) (by unfold m; omega)
  have h₂ := (h.mul Cert.x).weaken (e:=m) (by unfold m; omega)
  have p : K j (N i j (P i j t - P i j 0)) (i+1+j+(j+t)) 0 0 :=
    correction i j (short_P i j t)
  have q : K j (N i j (R i j t - W i j 0)) (i+1+j+(t-1)) 0 0 :=
    correction i j (short_R i j t)
  have h₃ := p.weaken (e:=m) (by unfold m D; omega)
  have h₄ := (q.mul Cert.x).weaken (e:=m) (by unfold m D; omega)
  have hc := ((h₁.add h₂).add h₃).add h₄
  rw [split_rank i j t ht]
  simpa [mainPart,m] using hc

/-- A polynomial and both noncancellation tests for the code enumerator. -/
theorem code_exact (i j : ℕ) :
    ∃ p : Poly, (p : S) = N i j (W i j 0) ∧ p.natDegree ≤ D i j ∧
      0 < atQ (1/2) p ∧ (0 < j → 0 < (-1 : ℚ)^i * atQ 1 p) := by
  choose u v hp hu hv using fun m => P_cert m j
  have all (m : ℕ) : Ranked (u 0) m j := by
    induction m using Nat.strong_induction_on with
    | ind m ih => exact (ranked_step hp m ih).2
  obtain ⟨y,⟨p,he,hd,ha,hb⟩,hy⟩ := (ranked_step hp i (fun m _ => all m)).1
  refine ⟨p,he,hd,?_,?_⟩
  · rw [ha,top]
    have := hu 0 rfl
    positivity
  · intro hj
    rw [hb,hy hj,← mul_assoc,← mul_pow]
    simpa using hv i hj
end
end DPS
