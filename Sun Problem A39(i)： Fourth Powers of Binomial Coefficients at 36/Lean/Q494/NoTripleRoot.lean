import Q494.TripleRoot
import Q494.DerivativeZero

namespace Q494
open Polynomial

theorem no_triple_root {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (a : K) (A B C D U V W : K[X]) (deg : A.natDegree < p) (hne : A ≠ 0)
    (ha : a ≠ 0) (hd : D.eval a ≠ 0)
    (hB : X * derivative A = B) (hC : X * derivative B = C)
    (ode : D * (X * derivative C) = U * A + V * B + W * C)
    (h0 : A.eval a = 0) (h1 : B.eval a = 0) : C.eval a ≠ 0 := by
  intro h2
  exact hne (derivative_zero_of_iterates p A a deg
    (triple_root_iterates a A B C D U V W ha hd hB hC ode h0 h1 h2))

end Q494
