import Mathlib

noncomputable section
namespace Q494.ParamGerm
open Filter Topology PowerSeries
variable {ι : Type*}

abbrev Pair (ι : Type*) := (ι → ℂ) × PowerSeries ℂ

def const (ι : Type*) : ℂ →+* Pair ι where
  toFun c := (fun _ => c, PowerSeries.C c)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

def center : Pair ι →+* ℂ :=
  PowerSeries.constantCoeff.comp (RingHom.snd _ _)

theorem center_const (c : ℂ) : center (const ι c) = c := by
  change PowerSeries.constantCoeff (PowerSeries.C c) = c
  simp

def coordinate (z : ι → ℂ) : Pair ι := (z, X)

theorem center_coord (z : ι → ℂ) : center (coordinate z) = 0 := by
  change PowerSeries.constantCoeff (X : PowerSeries ℂ) = 0
  simp

def Good (l : Filter ι) (z : ι → ℂ) : ℕ → Pair ι → Prop
  | 0, _ => True
  | n+1, a => Tendsto a.1 l (𝓝 (center a)) ∧
      ∃ b, a = const ι (center a) + coordinate z * b ∧ Good l z n b

variable {l : Filter ι} {z : ι → ℂ} {a b : Pair ι}

theorem lower {n : ℕ} (h : Good l z (n+1) a) : Good l z n a := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    obtain ⟨ht,c,hc,hs⟩ := h
    exact ⟨ht,c,hc,ih hs⟩

theorem good_const (l : Filter ι) (z : ι → ℂ) (n : ℕ) (u : ℂ) :
    Good l z n (const ι u) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,const ι 0,?_,ih 0⟩
    · rw [center_const]
      exact tendsto_const_nhds
    · rw [center_const, map_zero, mul_zero, add_zero]

theorem good_add {n : ℕ} (ha : Good l z n a) (hb : Good l z n b) :
    Good l z n (a+b) := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hta,c,hc,hs⟩ := ha
    obtain ⟨htb,d,hd,ht⟩ := hb
    refine ⟨?_, c+d, ?_, ih hs ht⟩
    · rw [map_add]
      exact hta.add htb
    · rw [map_add, map_add]
      linear_combination hc + hd

theorem good_neg {n : ℕ} (ha : Good l z n a) : Good l z n (-a) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hta,c,hc,hs⟩ := ha
    refine ⟨?_, -c, ?_, ih hs⟩
    · rw [map_neg]
      exact hta.neg
    · rw [map_neg, map_neg]
      linear_combination -hc

set_option maxHeartbeats 1200000 in
theorem good_mul {n : ℕ} (ha : Good l z n a) (hb : Good l z n b) :
    Good l z n (a*b) := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    have hb' := lower hb
    obtain ⟨hta,c,hc,hs⟩ := ha
    obtain ⟨htb,d,hd,ht⟩ := hb
    refine ⟨?_, c*b + const ι (center a)*d, ?_,
      good_add (ih hs hb') (ih (good_const _ _ _ _) ht)⟩
    · rw [map_mul]
      exact hta.mul htb
    · rw [map_mul, map_mul]
      linear_combination b*hc + const ι (center a)*hd

def ring (l : Filter ι) (z : ι → ℂ) : Subring (Pair ι) where
  carrier := {a | ∀ n, Good l z n a}
  zero_mem' := by intro n; simpa only [map_zero] using good_const l z n 0
  one_mem' := by intro n; simpa only [map_one] using good_const l z n 1
  add_mem' ha hb n := good_add (ha n) (hb n)
  neg_mem' ha n := good_neg (ha n)
  mul_mem' ha hb n := good_mul (ha n) (hb n)

def expansion (l : Filter ι) (z : ι → ℂ) : ring l z →+* PowerSeries ℂ :=
  (RingHom.snd _ _).comp (ring l z).subtype

def eval (l : Filter ι) (z : ι → ℂ) (i : ι) : ring l z →+* ℂ :=
  (Pi.evalRingHom (fun _ : ι => ℂ) i).comp ((RingHom.fst _ _).comp (ring l z).subtype)

def parameter (h : Tendsto z l (𝓝 0)) : ring l z := by
  refine ⟨coordinate z, ?_⟩
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    refine ⟨?_,const ι 1,?_,good_const _ _ _ _⟩
    · rw [center_coord]
      exact h
    · rw [center_coord, map_zero, map_one, mul_one, zero_add]

theorem regular (a : ring l z) :
    Tendsto (fun i => eval l z i a) l (𝓝 (constantCoeff (expansion l z a))) := by
  have h : Good l z 1 a.val := a.property 1
  exact h.1

theorem coord_cancel (hn : ∀ i, z i ≠ 0) (h : coordinate z * a = coordinate z * b) :
    a = b := by
  apply Prod.ext
  · funext i
    exact mul_left_cancel₀ (hn i) (congrArg (fun p : Pair ι => p.1 i) h)
  · have he : (X : PowerSeries ℂ)*a.2 = X*b.2 := congrArg Prod.snd h
    ext n
    have e := congrArg (coeff (n+1)) he
    rwa [coeff_succ_X_mul, coeff_succ_X_mul] at e

theorem divisible (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0) (a : ring l z)
    (ha : constantCoeff (expansion l z a) = 0) : parameter h ∣ a := by
  have hc : center a.val = 0 := ha
  have hg : ∀ n, Good l z n a.val := a.property
  obtain ⟨_,b,hb,_⟩ := hg 1
  have hm : b ∈ ring l z := by
    intro n
    obtain ⟨_,c,he,hs⟩ := hg (n+1)
    have heq := coord_cancel hn (add_left_cancel (hb.symm.trans he))
    rw [heq]
    exact hs
  refine ⟨⟨b,hm⟩, ?_⟩
  apply Subtype.ext
  change a.val = coordinate z * b
  rwa [hc, map_zero, zero_add] at hb

end Q494.ParamGerm
