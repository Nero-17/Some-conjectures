import Q494.Defs

namespace Q494

private theorem principal_classes (c : ZMod 10) :
    c = 0 ∨ c^4 = 1 ∨ (2*c^4 = 2 ∧ 5*c = 0) ∨ (5*c^4 = 5 ∧ 4*c = 0) := by
  revert c
  decide +kernel

private theorem principal_finite (a b c d m k : ℤ) (h : a*d-b*c=1)
    (ht : 10 ∣ m*d-(1+m*k)*c) :
    ∃ r s t u : ℤ, r*u-s*t=1 ∧ 10 ∣ t ∧ r*a+s*c=1 ∧ t*a+u*c=m := by
  refine ⟨d-k*c, -b+k*a, m*d-(1+m*k)*c, -m*b+(1+m*k)*a, ?_, ht, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination m*h

theorem principal_entries (a b c d : ℤ) (h : a*d-b*c=1) :
    ∃ r s t u : ℤ, r*u-s*t=1 ∧ 10 ∣ t ∧
      (t*a+u*c=0 ∨ r*a+s*c=0 ∨ 10*(r*a+s*c)-5*(t*a+u*c)=0 ∨
        10*(r*a+s*c)-2*(t*a+u*c)=0) := by
  rcases principal_classes (c : ZMod 10) with h0 | h1 | ⟨h2,h5⟩ | ⟨h5,h4⟩
  · refine ⟨d,-b,-c,a,?_,?_, Or.inl ?_⟩
    · linear_combination h
    · apply dvd_neg.mpr
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 10).mp h0
    · ring
  · refine ⟨c,-a,d-d*c^3*c,-b+d*c^3*a,?_,?_, Or.inr (Or.inl ?_)⟩
    · linear_combination h
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
      push_cast
      linear_combination -(d : ZMod 10)*h1
    · ring
  · have ht : 10 ∣ 2*d-(1+2*(d*c^3-3))*c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
      push_cast
      linear_combination -(d : ZMod 10)*h2 + h5
    obtain ⟨r,s,t,u,hd,ht',ha,hc⟩ := principal_finite a b c d 2 (d*c^3-3) h ht
    exact ⟨r,s,t,u,hd,ht', Or.inr (Or.inr (Or.inl (by rw [ha,hc]; norm_num)))⟩
  · have ht : 10 ∣ 5*d-(1+5*(d*c^3-1))*c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
      push_cast
      linear_combination -(d : ZMod 10)*h5 + h4
    obtain ⟨r,s,t,u,hd,ht',ha,hc⟩ := principal_finite a b c d 5 (d*c^3-1) h ht
    exact ⟨r,s,t,u,hd,ht', Or.inr (Or.inr (Or.inr (by rw [ha,hc]; norm_num)))⟩

end Q494
