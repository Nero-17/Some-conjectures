import Q494.SchwarzChart
import Q494.SchwarzDen
import Q494.SchwarzDenLocal
import Q494.SchwarzNoPole

namespace Q494
open PowerSeries

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

structure SchwarzRationalChart (ι : PowerSeries K →+* L) (A B : Polynomial K) (t : L) where
  D : L →+ L
  E : L →+ L
  mulD : ∀ x y, D (x*y) = D x*y+x*D y
  mulE : ∀ x y, E (x*y) = E x*y+x*E y
  compat : ∀ f, D (ι f) = ι (derivative K f)
  chain : ∀ x, D x = D t * E x
  Z : PowerSeries K
  regular : coeff 1 Z ≠ 0
  rational : schwarzMob E (ι Z) * (t*(1-12*t-64*t^2))^2 * B.eval₂ (ι.comp C) t =
    A.eval₂ (ι.comp C) t

theorem schwarz_eval_cancel (ι : PowerSeries K →+* L) (A B P : Polynomial K)
    (hu : IsUnit B) (hp : A = P*B) (t S : L)
    (h : S * B.eval₂ (ι.comp C) t = A.eval₂ (ι.comp C) t) :
    S = P.eval₂ (ι.comp C) t := by
  have hn : B.eval₂ (ι.comp C) t ≠ 0 :=
    (hu.map (Polynomial.eval₂RingHom (ι.comp C) t)).ne_zero
  apply mul_right_cancel₀ hn
  rw [h, hp, Polynomial.eval₂_mul]

noncomputable def SchwarzRationalChart.toChart {ι : PowerSeries K →+* L}
    {A B : Polynomial K} {t : L} (c : SchwarzRationalChart ι A B t)
    (P : Polynomial K) (hu : IsUnit B) (hp : A = P*B) : SchwarzChart ι P t :=
  ⟨c.D,c.E,c.mulD,c.mulE,c.compat,c.chain,c.Z,c.regular,
    schwarz_eval_cancel ι A B P hu hp t _ c.rational⟩

theorem schwarz_den_branch (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (A B : Polynomial K) (a : K) (root : 1-12*a-64*a^2=0)
    (c : SchwarzRationalChart ι A B (ι (C a)+(ι X)^2))
    (hb : B.eval a = 0) : A.eval a = 0 := by
  obtain ⟨U,hU,hz⟩ := schwarz_regular ι c.D c.compat c.Z c.regular
  have he : c.E (ι c.Z) ≠ 0 := by
    intro h
    apply hz
    rw [c.chain (ι c.Z), h, mul_zero]
  obtain ⟨V,hV⟩ := schwarz_no_pole ι hi c.D c.E c.mulD c.mulE a (ι c.Z)
    (by rw [c.compat]; simp) (by rw [c.compat]; simp) he c.chain root U hU
  apply schwarz_den_local ι hi A B a (C a + X^2) V (by simp) _ hb
  rw [map_add, map_pow, hV]
  exact c.rational

theorem schwarz_den_ordinary (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (A B : Polynomial K) (a : K)
    (c : SchwarzRationalChart ι A B (ι (C a)+ι X))
    (hb : B.eval a = 0) : A.eval a = 0 := by
  obtain ⟨U,hU,_⟩ := schwarz_regular ι c.D c.compat c.Z c.regular
  have dt : c.D (ι (C a)+ι X) = 1 := by rw [map_add, c.compat, c.compat]; simp
  have hde : c.D = c.E := by
    ext x
    rw [c.chain x, dt, one_mul]
  rw [hde] at hU
  apply schwarz_den_local ι hi A B a (C a + X)
    (U*((C a + X)*(1-12*(C a + X)-64*(C a + X)^2))^2) (by simp) _ hb
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, ← hU]
  exact c.rational

end Q494
