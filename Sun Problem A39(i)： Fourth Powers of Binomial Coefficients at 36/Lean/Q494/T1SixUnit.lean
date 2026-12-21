import Q494.T1Lift

namespace Q494.Modular

theorem cmSixUnit (p : ℕ) [Fact p.Prime] (hp : 7 < p) : IsUnit (6 : ZMod (p^2)) := by
  have hn : ¬ (p : ℤ) ∣ 6 := by
    intro hd
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 6) hd
    omega
  simpa using cm_unit_mod_square (Fact.out : p.Prime) hn

end Q494.Modular
