import Q494.Defs
import Q494.A39H3Full

namespace Q494
open OMA.S_oeis_a202750

lemma bridge_S_row_36 (k : ℕ) :
    S k = OMA.S_oeis_a202750.row 36 k := by
  simp [S, OMA.S_oeis_a202750.row]

lemma V_eq_OMA_sum (n : ℕ) :
    V n = ∑ k ∈ Finset.range n,
      ((8 * k + 7 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 36 k := by
  unfold V
  apply Finset.sum_congr rfl
  intro k hk
  rw [bridge_S_row_36]
  push_cast
  rfl

theorem V_dvd_of_prime_not_dvd_36
    {p r n : ℕ}
    (hp : p.Prime)
    (hpx : ¬ (p : ℤ) ∣ 36)
    (hn : 0 < n)
    (hpn : p ^ r ∣ n) :
    (p : ℤ) ^ r ∣ V n := by
  rw [V_eq_OMA_sum]
  exact A202750.row_x36 p n r hp hpx hn hpn

theorem V_divisible (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ V n := by
  apply OMA.R_oeis_a202750_R1.dvd_of_prime_pow n (V n)
  intro p t hp hpt
  by_cases hpx : (p : ℤ) ∣ 36
  · rw [V_eq_OMA_sum]
    exact OMA.R_oeis_a202750_R1.local_of_dvd_x 36 8 7 p hp hpx (Or.inr (by norm_num)) n t hpt
  · exact V_dvd_of_prime_not_dvd_36 hp hpx hn hpt

end Q494
