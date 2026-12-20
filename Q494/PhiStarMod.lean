import Q494.PhiLocal

open Polynomial

noncomputable section
namespace Q494.PhiEisenstein

private theorem star_curve_ext {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (F G : Curve p →+* R) (hx : F (curveX p) = G (curveX p))
    (hy : F (curveY p) = G (curveY p)) (a : Curve p) : F a = G a := by
  let q := Ideal.Quotient.mk (Ideal.span {integralPhi p})
  have he : F.comp q = G.comp q := by
    apply Polynomial.ringHom_ext
    · have hi : (F.comp q).comp C = (G.comp q).comp C := by
        apply Polynomial.ringHom_ext
        · intro b
          rw [← ZMod.natCast_zmod_val b, map_natCast, map_natCast, map_natCast]
        · exact hx
      exact fun b => RingHom.congr_fun hi b
    · exact hy
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun he b

set_option maxHeartbeats 2000000 in
theorem star_mod {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] (f i : Curve p →+* S)
    (hx : f (curveX p) = i (curveX p) ^ p)
    (hy : (p : S) ∣ f (curveY p) - i (curveY p) ^ p) (a : Curve p) :
    (p : S) ∣ f a - (i a)^p := by
  let I : Ideal S := Ideal.span {(p : S)}
  let q := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rcases subsingleton_or_nontrivial (S ⧸ I) with hs | hn
  · exact Subsingleton.elim _ _
  have hzero : (p : S ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hdiv : ringChar (S ⧸ I) ∣ p :=
    (CharP.cast_eq_zero_iff (S ⧸ I) (ringChar (S ⧸ I)) p).mp hzero
  have hchar : ringChar (S ⧸ I) = p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv with hone | heq
    · have hbad := (CharP.cast_eq_zero_iff (S ⧸ I)
        (ringChar (S ⧸ I)) 1).mpr
        (show ringChar (S ⧸ I) ∣ 1 by rw [hone])
      simp at hbad
    · exact heq
  letI : CharP (S ⧸ I) p := hchar ▸
    (inferInstance : CharP (S ⧸ I) (ringChar (S ⧸ I)))
  rw [map_sub, sub_eq_zero, map_pow]
  refine star_curve_ext (q.comp f)
    ((frobenius (S ⧸ I) p).comp (q.comp i)) ?_ ?_ a
  · change q (f (curveX p)) = q (i (curveX p)) ^ p
    rw [hx, map_pow]
  · change q (f (curveY p)) = q (i (curveY p)) ^ p
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)

end Q494.PhiEisenstein
