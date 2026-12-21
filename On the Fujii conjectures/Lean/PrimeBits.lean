import CountingRace

namespace FujiiPaper.PrimeBits

/-- A one at each multiple of d in the first 2^k periods. -/
def periods (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let w := periods d k
    w ||| (w <<< (d*2^k))

theorem periods_bit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (periods d k).testBit i = true ↔ d ∣ i ∧ i < d*2^k := by
  induction k generalizing i with
  | zero =>
    simp only [periods,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hd⟩
    · rintro ⟨h,lt⟩; by_contra! pos
      exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero pos) h)
  | succ k ih =>
    let cut := d*2^k
    have dvdcut : d ∣ cut := dvd_mul_right _ _
    have width : d*2^(k+1) = cut+cut := by dsimp [cut]; ring
    simp only [periods,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,width]
    change (d ∣ i ∧ i < cut ∨ cut ≤ i ∧ d ∣ i-cut ∧ i-cut < cut) ↔ _
    by_cases hi : cut ≤ i
    · have div : d ∣ i-cut ↔ d ∣ i := by
        constructor
        · intro h
          simpa only [Nat.sub_add_cancel hi] using dvd_add h dvdcut
        · intro h; exact Nat.dvd_sub h dvdcut
      rw [div]; omega
    · omega

/-- Align a periodic word at an arbitrary block boundary. Capping the depth
at the required number of periods keeps the mask small even for large primes. -/
def divisorWord (d start width : ℕ) :=
  let k := (width/d+1).log2+1
  periods d k >>> (start%d)

theorem divisorWord_bit {d start width i : ℕ} (hd : 0 < d) (hi : i < width) :
    (divisorWord d start width).testBit i = true ↔ d ∣ start+i := by
  rw [divisorWord,Nat.testBit_shiftRight,periods_bit hd]
  have hm := Nat.mod_lt start hd
  have hwidth := Nat.mod_lt width hd
  have hex := Nat.mod_add_div width d
  have larger := Nat.lt_log2_self (n := width/d+1)
  have bound : start%d+i < d*2^((width/d+1).log2+1) := by
    have h := Nat.mul_le_mul_left d larger
    nlinarith
  rw [and_iff_left bound,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]

/-- Keep the divisibility flags starting at d², so a prime does not strike itself. -/
def compositeWord (d start width : ℕ) :=
  let skip := d^2-start
  (divisorWord d start width >>> skip) <<< skip

theorem compositeWord_bit {d start width i : ℕ} (hd : 0 < d) (hi : i < width) :
    (compositeWord d start width).testBit i = true ↔ d^2 ≤ start+i ∧ d ∣ start+i := by
  simp only [compositeWord,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases hs : d^2-start ≤ i
  · rw [Nat.add_sub_of_le hs,divisorWord_bit hd hi]; omega
  · omega

def sieveWord (divisors : List ℕ) (start width : ℕ) :=
  divisors.foldr (fun d w => compositeWord d start width ||| w) 0

theorem sieveWord_bit (ds : List ℕ) {start width i : ℕ} (hi : i < width)
    (hd : ∀ d ∈ ds, 0 < d) : (sieveWord ds start width).testBit i = true ↔
      ∃ d ∈ ds, d^2 ≤ start+i ∧ d ∣ start+i := by
  induction ds with
  | nil => simp [sieveWord]
  | cons d ds ih =>
    change (compositeWord d start width ||| sieveWord ds start width).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,compositeWord_bit (hd d (by simp)) hi,
      ih (fun j hj => hd j (by simp [hj]))]
    simp only [List.mem_cons]
    aesop

def smallPrimeDivisors (bound : ℕ) := (List.range (bound+1)).filter (fun d => decide d.Prime)

/-- Each zero bit is an actual prime and each one bit is composite. -/
theorem prime_iff_block_bit {start width i bound : ℕ} (hi : i < width)
    (hlo : 2 ≤ start+i) (hcap : start+i < (bound+1)^2) :
    (start+i).Prime ↔ (sieveWord (smallPrimeDivisors bound) start width).testBit i = false := by
  have mem (d : ℕ) : d ∈ smallPrimeDivisors bound ↔ d ≤ bound ∧ d.Prime := by
    simp [smallPrimeDivisors,Nat.lt_succ_iff]
  rw [← Bool.not_eq_true, sieveWord_bit _ hi (fun d h => ((mem d).mp h).2.pos)]
  constructor
  · rintro hp ⟨d,hd,hs,hdiv⟩
    have pd := ((mem d).mp hd).2
    rcases (Nat.dvd_prime hp).mp hdiv with h|h
    · exact pd.ne_one h
    · have := pd.two_le
      rw [← h] at hs; nlinarith
  · contrapose!
    intro h
    let d := (start+i).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hsq : d^2 ≤ start+i := Nat.minFac_sq_le_self (by omega) h
    have hle : d ≤ bound := by
      by_contra! hh
      have := Nat.pow_le_pow_left (show bound+1 ≤ d by omega) 2
      omega
    exact ⟨d,(mem d).mpr ⟨hle,hp⟩,hsq,Nat.minFac_dvd _⟩

end FujiiPaper.PrimeBits
