import Q494.CuspSign
namespace Q494

variable {S D : Type*} [CommRing S] [CommRing D]

theorem cusp_transport_pair {p : ℕ} (x y : D →+* S)
    {A B Z F FT : D} {J Js R Cs : S}
    (ho : 2 * ((p - 1) / 2) + 1 = p)
    (hp : (p : D)^2 = 0) (h2 : IsUnit (2 : S))
    (hf : IsUnit F) (ht : IsUnit FT)
    (hd : (p : D) * (A * Z - B) = 0 ∧ F = A * FT)
    (hfrob : (p : D) ∣ FT - F ^ p)
    (hJ : x F ^ 2 = J * y F ^ 2)
    (hJs : x FT ^ 2 = Js * (1 + 2 * (p : S) * x Z * Cs) * y FT ^ 2)
    (hr : R ^ 2 * J = Js) (hs : (p : S) ∣ R - J ^ ((p - 1) / 2)) :
    y A = R * (x A + (p : S) * Cs * x B) := by
  have hm (f : D →+* S) : (p : S) ∣ f FT - f F ^ p := by
    obtain ⟨d, hdvd⟩ := hfrob
    exact ⟨f d, by simpa only [map_sub, map_pow, map_mul, map_natCast] using congrArg f hdvd⟩
  have h0 : (p : S)^2 = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using congrArg x hp
  have hratio := cusp_ratio h0 hJ hJs hr h2 (ht.map x) (hf.map y)
    (cusp_ratio_sign ho hJ (hm x) (hm y) hs)
  refine transport_of_dwork_ratio (FT := x FT) (FT3 := y FT) (Fx := x F) (Fy := y F)
    (Z := x Z) ?_ ?_ hratio (ht.map x) (ht.map y)
  · constructor
    · simpa only [map_mul, map_sub, map_natCast, map_zero] using congrArg x hd.1
    · simpa only [map_mul] using congrArg x hd.2
  · simpa only [map_mul] using congrArg y hd.2

end Q494

