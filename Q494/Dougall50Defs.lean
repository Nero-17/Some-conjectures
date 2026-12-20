import Q494.DougallSpecial

namespace Q494
open Finset
noncomputable section

def d50F (n k : ℕ) (a b c : ℚ) : ℚ :=
  (a+2*(k:ℚ))*dougallRising a k*dougallRising b k*dougallRising c k*dougallRising (-(n:ℚ)) k /
  (a*(k.factorial:ℚ)*dougallRising (1+a-b) k*dougallRising (1+a-c) k*dougallRising (1+a+n) k)

def d50C (n : ℕ) (a b c : ℚ) : ℚ :=
  -(a+1)*(a+2)*b*c/((a+(n:ℚ)+1)*(1+a-b)*(1+a-c)*(1+a+(n:ℚ)+1))

def d50R (n : ℕ) (a b c : ℚ) : ℚ :=
  dougallRising (1+a) n * dougallRising (1+a-b-c) n /
    (dougallRising (1+a-b) n * dougallRising (1+a-c) n)

theorem d50_tail (x : ℚ) (k : ℕ) :
    dougallRising x (k+1) = dougallRising x k * (x+k) := by
  exact prod_range_succ (fun i : ℕ => x + (i : ℚ)) k

theorem d50_head (x : ℚ) (k : ℕ) :
    dougallRising x (k+1) = x * dougallRising (x+1) k := by
  induction k with
  | zero => simp [dougallRising]
  | succ k ih =>
    rw [d50_tail x (k+1), ih, d50_tail (x+1) k, Nat.cast_add, Nat.cast_one]
    ring

end
end Q494
