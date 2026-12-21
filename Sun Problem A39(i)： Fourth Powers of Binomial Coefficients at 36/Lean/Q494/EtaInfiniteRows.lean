import Q494.EtaInfinite
import Q494.EtaXRows

namespace Q494.Eta.PhiCert

open Filter Topology Q494.Eta.XCert

variable {R S : Type*} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S] [T2Space S]

def EulerBranch (w z r : R) (d j : ℕ) : Prop :=
  ∃ E : ℕ → R, (∀ m : ℕ, Tendsto (fun n : ℕ =>
    ∏ i ∈ Finset.range n, (1 - (w^j*z^d) ^ (m * (i + 1)))) atTop (𝓝 (E m))) ∧
    let a := (E 1 * E 2)^2
    let b := (E 5 * E 10)^2
    w^j*r*(a*b) = a^2 + 6*(w^j*z^d)*(a*b) + 25*(w^j*z^d)^2*b^2

theorem branch_to_jet (π : R →+* S) (hπ : Continuous π)
    (w z r : R) (hz : (π z)^13 = 0) (d j : ℕ) (hd : d ≠ 0)
    (h : EulerBranch w z r d j) : etaRow (π w) (π z) d j (π r) := by
  obtain ⟨E,hE,he⟩ := h
  have hq : (π (w^j*z^d))^13 = 0 := by
    rw [map_mul, map_pow, map_pow, mul_pow, ← pow_mul (π z), Nat.mul_comm d 13,
      pow_mul, hz, zero_pow hd, mul_zero]
  have hm (m : ℕ) : π (E m) = eulerValue ((π w)^j*(π z)^d) m := by
    simpa only [map_mul, map_pow] using map_euler_limit π hπ _ _ hq m (hE m)
  have hh := congrArg π he
  simp only [map_mul, map_add, map_pow, map_ofNat, hm] at hh
  exact hh

theorem infinite_five_rows (π : R →+* S) (hπ : Continuous π)
    (w z x a b c d : R) (hw : (π w)^2+π w+1=0) (hz : (π z)^13=0)
    (hx : EulerBranch w z x 3 0) (ha : EulerBranch w z a 9 0)
    (hb : EulerBranch w z b 1 0) (hc : EulerBranch w z c 1 1) (hd : EulerBranch w z d 1 2) :
    π x = evalRow (π w) (π z) (series 3 0) ∧ π a = evalRow (π w) (π z) (series 9 0) ∧
    π b = evalRow (π w) (π z) (series 1 0) ∧ π c = evalRow (π w) (π z) (series 1 1) ∧
    π d = evalRow (π w) (π z) (series 1 2) :=
  five_rows _ _ hw hz _ _ _ _ _
    (branch_to_jet π hπ w z x hz 3 0 (by decide) hx)
    (branch_to_jet π hπ w z a hz 9 0 (by decide) ha)
    (branch_to_jet π hπ w z b hz 1 0 (by decide) hb)
    (branch_to_jet π hπ w z c hz 1 1 (by decide) hc)
    (branch_to_jet π hπ w z d hz 1 2 (by decide) hd)

end Q494.Eta.PhiCert
