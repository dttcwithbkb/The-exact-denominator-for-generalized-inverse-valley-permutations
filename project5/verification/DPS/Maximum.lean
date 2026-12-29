module

public import DPS.Small

@[expose] public section

namespace DPS
open Finset
variable {u v w : Word} {r n : ℕ}

/-- A valid first block has larger values than the whole second block. -/
theorem valid_join (hu : Valid u) (hv : Valid v) : Valid (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons c u ih =>
    exact ⟨by change c ≤ (u ++ v).length; rw [List.length_append]; exact hu.1.trans (Nat.le_add_right ..),ih hu.2⟩

theorem E_join (hu : Valid u) (hr : r ≤ u.length) (v : Word) : E (u ++ v) r = E u r := by
  induction u generalizing r with
  | nil => simp at hr; simp [hr]
  | cons c u ih =>
    rw [List.length_cons] at hr
    rw [List.cons_append,E,E]
    have := hu.1
    split
    · rw [ih hu.2 (by omega),ih hu.2 hu.1]
    · exact ih hu.2 (by omega)

theorem E_over (hu : Valid u) (hn : u ≠ []) (hr : u.length < r) (v : Word) :
    E (u ++ v) r < r := by
  cases u with
  | nil => contradiction
  | cons c u =>
    rw [List.length_cons] at hr
    have := hu.1
    rw [List.cons_append,E,ite_eq_left (by omega)]
    have := E_le (u ++ v) c
    have := E_le (u ++ v) (r-1)
    omega

theorem H_join (hu : Valid u) (v : Word) : H (u ++ v) = H u + H v := by
  induction u with
  | nil => simp [H]
  | cons c u ih =>
    have h : inc c (u ++ v) = inc c u := by
      cases u with
      | nil => have : c = 0 := Nat.eq_zero_of_le_zero hu.1
               simp [inc,this]
      | cons => rfl
    rw [List.cons_append,H,H,ih hu.2,h]; omega

theorem join_stats (hu : Valid u) (v : Word) :
    I (u ++ v) = I u + I v ∧ J (u ++ v) = J u + J v + u.length * H v := by
  induction u with
  | nil => simp [I,J]
  | cons c u ih =>
    have h := H_join hu v
    rw [List.cons_append] at h
    have := E_cost u c
    rw [List.cons_append,I,I,J,J,di,di,dj,dj,h,E_join hu.2 hu.1,List.length_cons,Nat.succ_mul]
    obtain ⟨hi,hj⟩ := ih hu.2
    omega

/-- Equation (7) and its companion identities at the maximum. -/
theorem maximum_stats (hu : Valid u) (v : Word) :
    I (push u 0 ++ v) = I u + I v ∧
    J (push u 0 ++ v) = J u + J v + (u.length+1)*H v ∧
    H (push u 0 ++ v) = H u + (if u = [] then 0 else 1) + H v := by
  have hp := valid_push hu (Nat.zero_le _)
  have hs := step_costs hu (Nat.zero_le _)
  have h : H (push u 0) = H u + (if u = [] then 0 else 1) := by
    by_cases hn : u = []
    · subst u; rfl
    rw [H_push hn hu (Nat.zero_le _),ite_eq_left (Nat.zero_le _),ite_eq_right hn]
  rw [H_join hp,h,join_stats hp v |>.1,join_stats hp v |>.2,length_push,hs.1,
    hs.2.2.2 (Nat.zero_le _),hs.2.1 rfl]
  simp

theorem maximum_exists (hw : Valid w) (hn : w ≠ []) (hi : I w = 0) :
    ∃ u v, Valid u ∧ Valid v ∧ w = push u 0 ++ v := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a; exact ⟨[],w,trivial,hw.2,rfl⟩
    have hn' : w ≠ [] := List.ne_nil_of_length_pos (by have := hw.1; omega)
    rw [I,di] at hi
    obtain ⟨u,v,hu,hv,rfl⟩ := ih hw.2 hn' (by omega)
    have hb : a ≤ (push u 0).length := by
      by_contra! h
      have := E_over (valid_push hu (Nat.zero_le _)) (push_ne _ _) h v
      omega
    rw [length_push] at hb
    exact ⟨(a-1)::u,v,⟨by omega,hu⟩,hv,by simp [push,bump,rest,Nat.sub_add_cancel (by omega : 1 ≤ a)]⟩

theorem maximum_unique {x y : Word} (h : push u 0 ++ v = push x 0 ++ y) :
    u = x ∧ v = y := by
  induction u generalizing x with
  | nil => cases x <;> simp_all [push,bump,rest]
  | cons a u ih =>
    cases x with
    | nil => simp [push,bump] at h
    | cons b x =>
      simp [push,bump,rest] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      simp [h.1]

def av (n : ℕ) := (codes n).filter fun w => I w = 0

theorem mem_av : w ∈ av n ↔ w.length = n ∧ Valid w ∧ I w = 0 := by
  simp [av,and_assoc]

theorem av_sum {R : Type} [AddCommMonoid R] (n : ℕ) (f : Word → R) :
    ∑ w ∈ av (n+1), f w =
      ∑ m ∈ range (n+1), ∑ u ∈ av m, ∑ v ∈ av (n-m), f (push u 0 ++ v) := by
  let s := (range (n+1)).sigma fun m => av m ×ˢ av (n-m)
  let g (p : Σ _ : ℕ, Word × Word) := push p.2.1 0 ++ p.2.2
  trans ∑ p ∈ s, f (g p)
  · symm
    apply sum_bij (fun p _ => g p)
    · rintro ⟨m,u,v⟩ h
      simp only [s,mem_sigma,mem_range,mem_product,mem_av] at h
      obtain ⟨hm,⟨a,hu,hi⟩,b,hv,hj⟩ := h
      exact mem_av.mpr ⟨by simp [g,a,b]; omega,valid_join (valid_push hu (Nat.zero_le _)) hv,
        by simp [g,(maximum_stats hu v).1,hi,hj]⟩
    · rintro ⟨m,u,v⟩ h ⟨k,x,y⟩ e eq
      obtain ⟨rfl,rfl⟩ := maximum_unique (show push u 0 ++ v = push x 0 ++ y from eq)
      simp only [s,mem_sigma,mem_product,mem_av] at h e
      have : m = k := h.2.1.1.symm.trans e.2.1.1
      subst k; rfl
    · intro w hw
      obtain ⟨hl,hwv,hi⟩ := mem_av.mp hw
      obtain ⟨u,v,hu,hv,rfl⟩ := maximum_exists hwv (List.ne_nil_of_length_pos (by omega)) hi
      rw [List.length_append,length_push] at hl
      rw [(maximum_stats hu v).1] at hi
      exact ⟨⟨u.length,u,v⟩,by simp only [s,mem_sigma,mem_product,mem_range,mem_av]
                               exact ⟨by omega,⟨trivial,hu,by omega⟩,by omega,hv,by omega⟩,rfl⟩
    · intros; rfl
  · simp [s,g,sum_sigma,sum_product]

end DPS
