import Q494.PChoose

namespace Q494
open Finset

private theorem reflect_central_mod {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (z : ZMod p) (hz : 36*z = 1) :
    (∑ n ∈ range p, ((-1 : ZMod p)^n * ((2*n).choose n : ZMod p)) * z^n) =
      (jacobiSym 10 p : ZMod p) := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hh : 2 * ((p/2 : ℕ) : ZMod p) + 1 = 0 := by
    have he : 2*(p/2)+1 = p := by omega
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) he
  have hc (n : ℕ) (hn : n < p) :
      (n.centralBinom : ZMod p) = (-4 : ZMod p)^n * ((p/2).choose n : ZMod p) := by
    induction n with
    | zero => simp [Nat.centralBinom]
    | succ n ih =>
      have hnz : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
      apply mul_left_cancel₀ hnz
      have ha := congrArg (fun a : ℕ => (a : ZMod p)) (Nat.succ_mul_centralBinom_succ n)
      have hb := congrArg (fun a : ℤ => (a : ZMod p)) (pChoose_step (p/2) n)
      dsimp only at ha hb
      simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_sub, Int.cast_natCast] at hb
      push_cast at ha ⊢
      rw [ha, ih (by omega), pow_succ]
      linear_combination 4 * (-4 : ZMod p)^n * hb +
        2 * (-4 : ZMod p)^n * ((p/2).choose n : ZMod p) * hh
  have h3 : (3 : ZMod p) ≠ 0 := by
    have ht : ((3 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using ht
  calc
    _ = ∑ n ∈ range p, (4*z)^n * ((p/2).choose n : ZMod p) := by
      refine sum_congr rfl fun n hn => ?_
      rw [show ((2*n).choose n : ZMod p) = _ from hc n (mem_range.mp hn)]
      rw [mul_pow, ← mul_assoc ((-1 : ZMod p)^n) ((-4 : ZMod p)^n), ← mul_pow,
        show (-1 : ZMod p)*(-4) = 4 by ring]
      ring
    _ = ∑ n ∈ range (p/2+1), (4*z)^n * ((p/2).choose n : ZMod p) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro n _ hn
      simp only [mem_range, not_lt] at hn
      simp [Nat.choose_eq_zero_of_lt (show p/2 < n by omega)]
    _ = (4*z+1)^(p/2) := by simp [add_pow]
    _ = (jacobiSym 10 p : ZMod p) := by
      have hf : ((3 : ZMod p)^2)^(p/2) = 1 := by
        rw [← pow_mul, show 2*(p/2) = p-1 by omega]
        exact ZMod.pow_card_sub_one_eq_one h3
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
      push_cast
      calc
        _ = (4*z+1)^(p/2) * ((3 : ZMod p)^2)^(p/2) := by rw [hf, mul_one]
        _ = _ := by rw [← mul_pow, show (4*z+1)*3^2 = 10 by linear_combination hz]

theorem reflect_central {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (h36 : (36 : ZMod (p^2)) * (36 : ZMod (p^2))⁻¹ = 1) :
    (p : ZMod (p^2)) * (∑ n ∈ range p,
      ((-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))) * ((36 : ZMod (p^2))⁻¹)^n) =
        (p : ZMod (p^2)) * (jacobiSym 10 p : ZMod (p^2)) := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have lift (x y : ZMod (p^2)) (he : f x = f y) :
      (p : ZMod (p^2))*x = (p : ZMod (p^2))*y := by
    have hv := ZMod.natCast_zmod_val (x-y)
    have hd : p ∣ (x-y).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [map_natCast, map_sub, he, sub_self] using congrArg f hv
    obtain ⟨k,hk⟩ := hd
    rw [← sub_eq_zero, ← mul_sub, ← hv, hk, Nat.cast_mul, ← mul_assoc, ← sq,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  apply lift
  have hz : 36 * f ((36 : ZMod (p^2))⁻¹) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg f h36
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_intCast]
  exact reflect_central_mod h _ hz

end Q494
