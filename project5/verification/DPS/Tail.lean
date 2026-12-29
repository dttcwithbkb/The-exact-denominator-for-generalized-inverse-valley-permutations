module

public import DPS.Series

@[expose] public section

namespace DPS
noncomputable section
open Finset

/-! Lemma 4.1. Here p is the length and b is the last rank MINUS one.
New zero-based ranks for the two free steps are 0 and p. The d in
a sum over range k encodes a paid descent of cost d+1. -/
def tails (p b k : ℕ) : ℕ → ℤ
  | 0 => if k = 0 then 1 else 0
  | n+1 => tails (p+1) 0 k n + tails (p+1) p k n +
      ∑ d ∈ range k, if d < b then tails (p+1) (d+1) (k-(d+1)) n else 0

def T (p b k : ℕ) : S := PowerSeries.mk (tails p b k)
def stable (b k : ℕ) := T (b+k+1) b k
def star (k : ℕ) := stable k k
def tailPaid (p b k : ℕ) := ∑ d ∈ range k,
  if d < b then T (p+1) (d+1) (k-(d+1)) else 0
def stabPaid (b k : ℕ) := ∑ d ∈ range k,
  if d < b then stable (d+1) (k-(d+1)) else 0

theorem T_rec (p b k : ℕ) :
    T p b k = (if k = 0 then 1 else 0) +
      X * (T (p+1) 0 k + T (p+1) p k + tailPaid p b k) := by
  ext n
  rw [T,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [X,tails]
  | succ n =>
    simp only [tails,X,tailPaid,T,map_add,PowerSeries.coeff_succ_X_mul,map_sum,
      apply_ite (PowerSeries.coeff (n+1)),PowerSeries.coeff_one,map_zero,
      Nat.succ_ne_zero,↓reduceIte,ite_self,zero_add,PowerSeries.coeff_mk]
    simp [apply_ite (PowerSeries.coeff n)]

theorem T_eq {p q b a k : ℕ} (hp : k < p) (hq : k < q) (hh : min b k = min a k) :
    T p b k = T q a k := by
  ext n
  simp only [T,PowerSeries.coeff_mk]
  induction n generalizing p q b a k with
  | zero => simp [tails]
  | succ n ih =>
    rw [tails,tails,ih (p:=p+1) (q:=q+1) (a:=0) (k:=k) (b:=0) (by omega) (by omega) rfl,
      ih (p:=p+1) (q:=q+1) (a:=q) (k:=k) (b:=p) (by omega) (by omega) (by omega)]
    congr 1
    apply sum_congr rfl
    intro d hd
    rw [mem_range] at hd
    rw [if_congr (show d < b ↔ d < a by omega) rfl rfl]
    split
    · apply ih <;> omega
    · rfl

theorem T_stable {p k : ℕ} (hp : k < p) (b : ℕ) : T p b k = stable b k :=
  T_eq hp (by omega) rfl

theorem T_star {p b k : ℕ} (hp : k < p) (hb : k ≤ b) : T p b k = star k :=
  T_eq hp (by omega) (by omega)

theorem stable_rec (b k : ℕ) :
    stable b k = (if k = 0 then 1 else 0) +
      X * (stable 0 k + star k + stabPaid b k) := by
  let p := b+k+1
  have h : tailPaid p b k = stabPaid b k := by
    apply sum_congr rfl
    intro d _
    rw [T_stable (by unfold p; omega : k-(d+1) < p+1)]
  change T p b k = _
  rw [T_rec,h,T_stable (show k < p+1 by unfold p; omega) 0,
    T_star (show k < p+1 by unfold p; omega) (show k ≤ p by unfold p; omega)]

theorem T_free (p b : ℕ) (hp : 0 < p) : A * T p b 0 = 1 := by
  have h := stable_rec 0 0
  simp only [stabPaid,range_zero,sum_empty,add_zero,↓reduceIte,← show star 0 = stable 0 0 from rfl] at h
  rw [T_star hp (Nat.zero_le b),A,sub_mul,one_mul]
  exact sub_eq_iff_eq_add.mpr (by nth_rw 1 [h]; ring)

theorem stable_formula {k : ℕ} (hk : 0 < k) (b : ℕ) :
    A * stable b k = X * (A * stabPaid b k + X * stabPaid k k) := by
  have step (a : ℕ) : stable a k = X * (stable 0 k + star k + stabPaid a k) := by
    simpa [hk.ne'] using stable_rec a k
  have h0 := step 0
  have hs : star k = X * (stable 0 k + star k + stabPaid k k) := step k
  rw [show stabPaid 0 k = 0 by simp [stabPaid],add_zero] at h0
  have u : A * (stable 0 k + star k) = X * stabPaid k k := by
    rw [A,sub_mul,one_mul]
    apply sub_eq_iff_eq_add.mpr
    calc
      _ = X * (stable 0 k + star k) + X * (stable 0 k + star k + stabPaid k k) :=
        congrArg₂ (·+·) h0 hs
      _ = _ := by ring
  rw [step b,mul_left_comm,mul_add,u,add_comm (X * stabPaid k k)]

end
end DPS
