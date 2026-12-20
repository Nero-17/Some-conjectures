import Q494.SchwarzActualOrder

namespace Q494
open Filter Topology

theorem trace50_branch_values (X : ℂ → ℂ) (Q : Polynomial ℂ) (zp zm : ℂ)
    (hp : X zp = 16) (hm : X zm = -4)
    (ep : schwarzActual X zp = Q.eval (X zp))
    (em : schwarzActual X zm = Q.eval (X zm)) :
    Q.eval 16 = 16^2*(2*16-12)^2*(3/8) ∧
    Q.eval (-4) = (-4)^2*(2*(-4)-12)^2*(3/8) := by
  rw [hp] at ep
  rw [hm] at em
  rw [← ep, ← em]
  norm_num [schwarzActual, hp, hm]

theorem trace50_branch_continuation (X : ℂ → ℂ) (Q : Polynomial ℂ) (z a : ℂ)
    (hx : AnalyticAt ℂ X z) (ha : (a-16)*(a+4) = 0)
    (ho : analyticOrderAt (fun u => X u - a) z = 2)
    (he : ∀ᶠ u in 𝓝[≠] z, schwarzActual X u = Q.eval (X u)) :
    schwarzActual X z = Q.eval (X z) := by
  have han : AnalyticAt ℂ (fun u => X u - a) z := hx.sub analyticAt_const
  obtain ⟨w,hw,hdw,hwa,heq⟩ := sun_order_root (n := 2) han (by simpa using ho) (by decide)
  have hs : AnalyticAt ℂ (schwarzActual X) z := by
    apply schwarz_actual_two X w z a hx hwa hw hdw ha
    filter_upwards [heq] with u hu
    exact (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
  have hq : ContinuousAt (fun u => Q.eval (X u)) z :=
    Q.continuous.continuousAt.comp hx.continuousAt
  have ht : Tendsto (schwarzActual X) (𝓝[≠] z) (𝓝 (schwarzActual X z)) :=
    hs.continuousAt.continuousWithinAt
  exact tendsto_nhds_unique (ht.congr' he) hq.continuousWithinAt

theorem trace56_branch_values_of_order (X : ℂ → ℂ) (Q : Polynomial ℂ) (zp zm : ℂ)
    (hp : X zp = 16) (hm : X zm = -4)
    (hxp : AnalyticAt ℂ X zp) (hxm : AnalyticAt ℂ X zm)
    (hop : analyticOrderAt (fun u => X u - 16) zp = 2)
    (hom : analyticOrderAt (fun u => X u - (-4)) zm = 2)
    (hep : ∀ᶠ u in 𝓝[≠] zp, schwarzActual X u = Q.eval (X u))
    (hem : ∀ᶠ u in 𝓝[≠] zm, schwarzActual X u = Q.eval (X u)) :
    Q.eval 16 = 38400 ∧ Q.eval (-4) = 2400 := by
  have ep := trace50_branch_continuation X Q zp 16 hxp (by norm_num) hop hep
  have em := trace50_branch_continuation X Q zm (-4) hxm (by norm_num) hom hem
  have h := trace50_branch_values X Q zp zm hp hm ep em
  norm_num at h
  exact h

end Q494
