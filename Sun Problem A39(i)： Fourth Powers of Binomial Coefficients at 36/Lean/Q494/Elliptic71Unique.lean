import Q494.Elliptic71Cover
import Q494.Elliptic71Distinct

namespace Q494

def elliptic71Image (r : ℤ) (z : ℂ) : Prop :=
  ∃ p q s t : ℤ, p*t-q*s = 1 ∧ 10 ∣ s ∧
    (p : ℂ) * ((r + Complex.I) / 10) + q = z * (s * ((r + Complex.I) / 10) + t)

theorem elliptic71_disjoint (z : ℂ) (hp : elliptic71Image 3 z)
    (hm : elliptic71Image (-3) z) : False := by
  obtain ⟨p,q,s,t,hd,hs,h⟩ := hp
  obtain ⟨a,b,c,d,he,hc,k⟩ := hm
  apply elliptic71_distinct (d*p-b*s) (d*q-b*t) (a*s-c*p) (a*t-c*q)
  · linear_combination (a*d-b*c)*hd + he
  · exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_left hc _)
  push_cast at h k ⊢
  linear_combination (c*((-3+Complex.I)/10)+d)*h - (s*((3+Complex.I)/10)+t)*k

theorem elliptic71_unique (a b c d : ℤ) (z : ℂ) (hz : 0 < z.im)
    (hdet : a*d-b*c = 1) (hl : 10 ∣ c)
    (hell : (a+d)^2 < 4) (hfix : a*z+b = z*(c*z+d)) :
    ∃! r : ℤ, (r = 3 ∨ r = -3) ∧ elliptic71Image r z := by
  obtain ⟨r,p,q,s,t,hr,hd,hs,h⟩ := elliptic71_all a b c d z hz hdet hl hell hfix
  have hp : elliptic71Image r z := ⟨p,q,s,t,hd,hs,h⟩
  refine ⟨r, ⟨hr,hp⟩, ?_⟩
  rintro u ⟨hu, hu'⟩
  rcases hr with rfl | rfl <;> rcases hu with rfl | rfl
  · rfl
  · exact (elliptic71_disjoint z hp hu').elim
  · exact (elliptic71_disjoint z hu' hp).elim
  · rfl

end Q494
