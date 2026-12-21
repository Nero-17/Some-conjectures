import Mathlib

/-!
# Integer means of the fourth-power binomial triangle (OEIS A202750)

Zhi-Wei Sun conjectured twelve integer means in Section 3 of
*Conjectures and results on x² mod p² with 4p = x² + dy²*, arXiv:1103.4325.
The four entries in each row below give the parameter x, the weight Ak+B and the
denominator Dn, in the order (x,A,B,D). Section 3.5 contains two integer means.
The other rows come from Sections 3.1–3.3 and 3.6–3.12.

Sources: https://oeis.org/A202750 and https://arxiv.org/abs/1103.4325.
-/

namespace OMA.S_oeis_a202750

/-- The polynomial given by row k of the fourth-power binomial triangle. -/
def row (x : ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j:ℤ)^4*x^j

/-- Integrality of the indicated mean for all positive lengths. -/
def integerMean (x : ℤ) (A B D : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → (D:ℤ)*n ∣ ∑ k ∈ Finset.range n, ((A*k+B:ℕ):ℤ)*row x k

end OMA.S_oeis_a202750

