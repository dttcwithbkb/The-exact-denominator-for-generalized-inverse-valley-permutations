module

public import DPS.Tail
public import DPS.Assembly

@[expose] public section

namespace DPS
noncomputable section
open Finset
def F (p b k : ℕ) := A^(k+1) * T p b k
def FS (b k : ℕ) := A^(k+1) * stable b k
def weight (b d : ℕ) := if d < b then A + X else X

theorem stable_norm {k : ℕ} (hk : 0 < k) (b : ℕ) :
    FS b k = ∑ d ∈ range k, X * (weight b d * (A^d * FS (d+1) (k-(d+1)))) := by
  unfold FS
  rw [pow_succ,mul_assoc,stable_formula hk]
  simp only [stabPaid,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  rw [mem_range] at hd
  rw [ite_eq_left hd,← mul_assoc (A^d),← pow_add,show d+(k-(d+1)+1) = k by omega]
  unfold weight
  split <;> ring

theorem short_norm {k : ℕ} (hk : 0 < k) (p b : ℕ) :
    F p b k = X * (F (p+1) 0 k + F (p+1) p k +
      ∑ d ∈ range k, if d < b then A^(d+1) * F (p+1) (d+1) (k-(d+1)) else 0) := by
  unfold F
  rw [T_rec,ite_eq_right hk.ne',zero_add,mul_left_comm,mul_add (A^(k+1)),mul_add (A^(k+1))]
  simp only [tailPaid,mul_sum]
  congr 2
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  split
  · rw [← mul_assoc,← pow_add,show d+1+(k-(d+1)+1) = k+1 by omega]
  · rw [mul_zero]

theorem weight_cert (b d : ℕ) :
    Cert (weight b d) 1 (1/2) (if d < b then 0 else 1) := by
  unfold weight
  split
  · simpa using Cert.denA.add Cert.x
  · exact Cert.x

def value (k : ℕ) := (1/4 : ℚ)^k

theorem stable_degree (k b : ℕ) :
    K (if k ≤ b then 1 else 0) (FS b k) (2*k) (value k) (if k = 0 then 1 else 0) := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      rw [FS,stable,pow_one,T_free _ _ (by omega)]
      simp only [value,pow_zero,↓reduceIte]
      exact ⟨_,Cert.one,fun _ => rfl⟩
    rw [stable_norm (by omega),ite_eq_right hk]
    let s := if k ≤ b then 1 else 0
    let U (d : ℕ) : ℚ := if d = 0 then value k else 0
    let G (d : ℕ) := X * (weight b d * (A^d * FS (d+1) (k-(d+1))))
    have each (d : ℕ) (hd : d ∈ range k) : K s (G d) (2*k) (U d) 0 := by
      rw [mem_range] at hd
      obtain ⟨v,h,_⟩ := ih (k-(d+1)) (by omega) (d+1)
      have c := (Cert.x.mul ((weight_cert b d).mul ((Cert.denA.pow d).mul h))).weaken
        (e:=2*k) (by omega)
      have he : 1/2 * (1/2 * ((0:ℚ)^d * value (k-(d+1)))) = U d := by
        by_cases h0 : d = 0
        · subst d; cases k with
          | zero => contradiction
          | succ k => simp [U,value,pow_succ]; ring
        · simp [U,h0,zero_pow h0]
      rw [he] at c
      refine ⟨_,c,?_⟩
      unfold s
      split
      · simp [show d < b by omega]
      · simp
    have eq : ∑ d ∈ range k, U d = value k := by simp [U,show 0 < k by omega]
    rw [← eq]
    exact K.sum each

theorem tail_degree (k p b : ℕ) :
    ∃ v, Cert (F p b k) (2*k+(k+1-p)) (value k) v := by
  suffices ∀ n k p b, 2*k + (k+1-p) = n → ∃ v, Cert (F p b k) n (value k) v from
    this _ _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k p b he
    by_cases hs : k < p
    · obtain ⟨_,hc,_⟩ := stable_degree k b
      rw [F,T_stable hs]
      exact ⟨_,hc.weaken (by omega)⟩
    by_cases hk : k = 0
    · subst k
      have hz : A*T p b 0 = 1 := by
        have ht (n : ℕ) : tails p b 0 n = tails 1 0 0 n := by
          cases n with
          | zero => rfl
          | succ n =>
            have hg (a c : ℕ) : tails (a+1) c 0 n = tails 1 0 0 n := by
              have := congrArg (PowerSeries.coeff n)
                (T_eq (p:=a+1) (q:=1) (b:=c) (a:=0) (k:=0) (by omega) (by omega) (by simp))
              simpa [T] using this
            rw [tails,tails]
            simp only [range_zero,sum_empty,hg]
        have eq : T p b 0 = T 1 0 0 := by ext n; simp [T,ht]
        rw [eq,T_free _ _ (by decide)]
      rw [F,pow_one,hz,value,pow_zero]
      exact ⟨_,Cert.one⟩
    rw [short_norm (by omega)]
    obtain ⟨_,h₀⟩ := ih (2*k+(k+1-(p+1))) (by omega) k (p+1) 0 rfl
    obtain ⟨_,h₁⟩ := ih (2*k+(k+1-(p+1))) (by omega) k (p+1) p rfl
    let G (d : ℕ) := if d < b then A^(d+1) * F (p+1) (d+1) (k-(d+1)) else 0
    have each (d : ℕ) (hd : d ∈ range k) : K 0 (G d) (n-1) 0 0 := by
      rw [mem_range] at hd
      unfold G
      split
      · obtain ⟨_,h⟩ := ih (2*(k-(d+1))+(k-(d+1)+1-(p+1))) (by omega)
          (k-(d+1)) (p+1) (d+1) rfl
        have c := ((Cert.denA.pow (d+1)).mul h).weaken (e:=n-1) (by omega)
        simp only [zero_pow (Nat.succ_ne_zero d),zero_mul] at c
        exact ⟨_,c,by simp⟩
      · exact K.zero
    obtain ⟨_,hc,_⟩ := K.sum each
    have c := (Cert.x.mul (((h₀.add h₁).weaken (e:=n-1) (by omega)).add hc)).weaken
      (e:=n) (by omega)
    rw [sum_const_zero,show (1:ℚ)/2*(value k+value k+0) = value k by ring] at c
    exact ⟨_,c⟩

theorem star_one (k : ℕ) :
    Cert (A^(k+1)*star k) (2*k) (value k) (if k = 0 then 1 else 0) := by
  obtain ⟨_,c,h⟩ := stable_degree k k
  rw [h (by simp)] at c
  exact c

end
end DPS
