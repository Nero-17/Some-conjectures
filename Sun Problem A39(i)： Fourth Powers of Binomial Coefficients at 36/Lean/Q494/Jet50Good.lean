import Q494.LocalParamGerm

namespace Q494.ParamGerm
open Filter Topology PowerSeries

theorem jet50_good_congr {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hn : ∀ i, z i ≠ 0) {n : ℕ} {a b : Pair ι} (ha : Good l z n a)
    (he : a.1 =ᶠ[l] b.1) (hs : a.2 = b.2) : Good l z n b := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨ht,c,hc,hg⟩ := ha
    have h0 : center a = center b := congrArg constantCoeff hs
    let d : Pair ι := (fun i => (b.1 i - center b) / z i, c.2)
    refine ⟨?_,d,?_,ih hg ?_ rfl⟩
    · rw [← h0]
      exact ht.congr' he
    · apply Prod.ext
      · funext i
        change b.1 i = center b + z i * ((b.1 i - center b) / z i)
        rw [mul_div_cancel₀ _ (hn i)]
        ring
      · have e : a.2 = PowerSeries.C (center a) + PowerSeries.X * c.2 :=
          congrArg (fun u : Pair ι => u.2) hc
        change b.2 = PowerSeries.C (center b) + PowerSeries.X * c.2
        rw [← h0, ← hs]
        exact e
    · filter_upwards [he] with i hi
      change c.1 i = (b.1 i - center b) / z i
      have e : a.1 i = center a + z i * c.1 i := congrArg (fun u : Pair ι => u.1 i) hc
      rw [← hi, e, h0, eq_div_iff (hn i)]
      ring

end Q494.ParamGerm
