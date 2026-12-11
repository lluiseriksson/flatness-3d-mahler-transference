import Flt3Beta3.Rat3D

namespace Flt3Beta3

/-!
# Flt3Beta3.MinkowskiParity
Standalone `Init`-only formalization of:
1. Minkowski's Parity Lemma,
2. The 3-Line Elimination of `D = 3` (`D3_cyc`),
3. The exact Book Proof of `β₂ = 4/3` directly from the geometric parameters
   `0 ≤ s1, s2, t ≤ D` (with `D > 0`), eliminating any gap between algebra and geometry!
-/

theorem minkowski_parity_midpoint (a p q m : V3) (S : Int)
    (hmid : add3 p q = smul3 2 m)
    (hp : iabs (dot3 a p) ≤ S)
    (hq : iabs (dot3 a q) ≤ S)
    (hstrict : iabs (dot3 a p) < S ∨ iabs (dot3 a q) < S) :
    iabs (dot3 a m) < S := by
  have h2 : dot3 a p + dot3 a q = 2 * dot3 a m := by
    cases a; cases p; cases q; cases m
    simp only [add3, smul3, V3.mk.injEq] at hmid
    simp only [dot3]
    grind
  unfold iabs at *
  split at hp <;> split at hq <;> split <;> omega

theorem d3_cyc_eliminated (a : V3) (S : Int)
    (h1 : iabs (dot3 a ⟨1, 0, 0⟩) ≤ S)
    (h2 : iabs (dot3 a ⟨0, 1, 0⟩) ≤ S)
    (h3 : iabs (dot3 a ⟨-1, -1, 3⟩) ≤ S)
    (hdistinct :
      (iabs (dot3 a ⟨0, 1, 0⟩) < S ∧ iabs (dot3 a ⟨-1, -1, 3⟩) < S) ∨
      (iabs (dot3 a ⟨1, 0, 0⟩) < S ∧ iabs (dot3 a ⟨-1, -1, 3⟩) < S) ∨
      (iabs (dot3 a ⟨1, 0, 0⟩) < S ∧ iabs (dot3 a ⟨0, 1, 0⟩) < S)) :
    iabs (dot3 a ⟨0, 0, 1⟩) < S := by
  cases a
  simp only [dot3, iabs] at *
  grind

/-- Helper: if `-D ≤ a < 0` and `-D ≤ b < 0` with `D > 0`, then `a * b ≤ D * D`. -/
theorem neg_pair_prod_le_sq (D a b : Int) (hD : 0 < D)
    (ha1 : -D ≤ a) (ha2 : a < 0) (hb1 : -D ≤ b) (hb2 : b < 0) :
    a * b ≤ D * D := by
  have ha' : 0 ≤ -a ∧ -a ≤ D := by omega
  have hb' : 0 ≤ -b ∧ -b ≤ D := by omega
  have h1 : (-a) * (-b) ≤ D * (-b) := Int.mul_le_mul_of_nonneg_right ha'.2 hb'.1
  have h2 : D * (-b) ≤ D * D := Int.mul_le_mul_of_nonneg_left hb'.2 (Int.le_of_lt hD)
  have h3 : (-a) * (-b) = a * b := Int.neg_mul_neg a b
  omega

/-- Exact Book Proof of `β₂ = 4/3` DIRECTLY from the geometric parameters
`s1 = p/D, s2 = q/D, t = r/D ∈ [0, 1]` (`0 ≤ p, q, r ≤ D`, `D > 0`)!
The three cleared-denominator inequalities corresponding to
`h(e1) > 4/3`, `h(e2) > 4/3`, `h(e1 + e2) > 4/3` are:
  (1) `3 * (D - r + p) * D > 4 * (D * (D - r) + p * r)`
  (2) `3 * (r + q) * D     > 4 * (r * D + q * (D - r))`
  (3) `3 * (2 * D - p - q) * D > 4 * (D * D - p * q)`.
Setting `u = 2*p - D`, `v = 2*q - D`, `w = 2*r - D ∈ [-D, D]` (so `4X = 2u/D`, etc.),
these rewrite identically as:
  `(D + 2u)(D - 2w) > D²`, `(D + 2v)(D + 2w) > D²`, `(D - 2u)(D - 2v) > D²`.
Every factor lies in `[-D, 3D]`, so no pair can be both negative (else product `≤ D²`);
hence all six factors are strictly positive, and multiplying all three gives
  `(D² - 4u²)(D² - 4v²)(D² - 4w²) > D⁶`, contradiction! -/
theorem beta2_exact_from_geometric_params (D p q r : Int)
    (hD : 0 < D)
    (hp : 0 ≤ p ∧ p ≤ D)
    (hq : 0 ≤ q ∧ q ≤ D)
    (hr : 0 ≤ r ∧ r ≤ D)
    (he1  : 4 * (D * (D - r) + p * r) < 3 * (D - r + p) * D)
    (he2  : 4 * (r * D + q * (D - r)) < 3 * (r + q) * D)
    (he12 : 4 * (D * D - p * q)       < 3 * (2 * D - p - q) * D) : False := by
  let u : Int := 2 * p - D
  let v : Int := 2 * q - D
  let w : Int := 2 * r - D
  have hu : -D ≤ u ∧ u ≤ D := by omega
  have hv : -D ≤ v ∧ v ≤ D := by omega
  have hw : -D ≤ w ∧ w ≤ D := by omega
  have h1 : D * D < (D + 2 * u) * (D - 2 * w) := by
    have : (D + 2 * u) * (D - 2 * w) - D * D = 4 * (3 * (D - r + p) * D - 4 * (D * (D - r) + p * r)) := by
      dsimp only [u, w]; grind
    omega
  have h2 : D * D < (D + 2 * v) * (D + 2 * w) := by
    have : (D + 2 * v) * (D + 2 * w) - D * D = 4 * (3 * (r + q) * D - 4 * (r * D + q * (D - r))) := by
      dsimp only [v, w]; grind
    omega
  have h3 : D * D < (D - 2 * u) * (D - 2 * v) := by
    have : (D - 2 * u) * (D - 2 * v) - D * D = 4 * (3 * (2 * D - p - q) * D - 4 * (D * D - p * q)) := by
      dsimp only [u, v]; grind
    omega
  -- Sign-case elimination: since each factor lies in [-D, 3D], if two factors of any
  -- product > D^2 were negative, their product would be <= (-D)(-D) = D^2, contradiction!
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have pos_pair : ∀ a b : Int, -D ≤ a → -D ≤ b → D * D < a * b → 0 < a ∧ 0 < b := by
    intro a b ha hb hprod
    by_cases ha0 : 0 < a
    · refine ⟨ha0, ?_⟩
      by_cases hb0 : 0 < b
      · exact hb0
      · have : a * b ≤ 0 := by
          have := Int.mul_nonneg (Int.le_of_lt ha0) (show 0 ≤ -b by omega)
          have hneg : a * (-b) = -(a * b) := Int.mul_neg a b
          omega
        omega
    · have ha_le : a ≤ 0 := by omega
      by_cases ha_eq : a = 0
      · rw [ha_eq, Int.zero_mul] at hprod; omega
      · have ha_lt : a < 0 := by omega
        by_cases hb0 : 0 ≤ b
        · have : a * b ≤ 0 := by
            have := Int.mul_nonneg (show 0 ≤ -a by omega) hb0
            have hneg : (-a) * b = -(a * b) := Int.neg_mul a b
            omega
          omega
        · have hb_lt : b < 0 := by omega
          have := neg_pair_prod_le_sq D a b hD ha ha_lt hb hb_lt
          omega
  have ⟨hpu, hmw⟩ := pos_pair (D + 2 * u) (D - 2 * w) (by omega) (by omega) h1
  have ⟨hpv, hpw⟩ := pos_pair (D + 2 * v) (D + 2 * w) (by omega) (by omega) h2
  have ⟨hmu, hmv⟩ := pos_pair (D - 2 * u) (D - 2 * v) (by omega) (by omega) h3
  -- Now ALL SIX factors are strictly positive! Multiply the three strict inequalities!
  have h1pos : 0 < (D + 2 * u) * (D - 2 * w) := Int.mul_pos hpu hmw
  have h2pos : 0 < (D + 2 * v) * (D + 2 * w) := Int.mul_pos hpv hpw
  have h12 : (D * D) * (D * D) < ((D + 2 * u) * (D - 2 * w)) * ((D + 2 * v) * (D + 2 * w)) :=
    Int.lt_trans (Int.mul_lt_mul_of_pos_right h1 hD2) (Int.mul_lt_mul_of_pos_left h2 h1pos)
  have h12pos : 0 < ((D + 2 * u) * (D - 2 * w)) * ((D + 2 * v) * (D + 2 * w)) :=
    Int.mul_pos h1pos h2pos
  have h123 :
      ((D * D) * (D * D)) * (D * D)
      < (((D + 2 * u) * (D - 2 * w)) * ((D + 2 * v) * (D + 2 * w))) * ((D - 2 * u) * (D - 2 * v)) :=
    Int.lt_trans (Int.mul_lt_mul_of_pos_right h12 hD2) (Int.mul_lt_mul_of_pos_left h3 h12pos)
  have hregroup :
      (((D + 2 * u) * (D - 2 * w)) * ((D + 2 * v) * (D + 2 * w))) * ((D - 2 * u) * (D - 2 * v))
      = ((D * D - 4 * (u * u)) * (D * D - 4 * (v * v))) * (D * D - 4 * (w * w)) := by
    grind
  rw [hregroup] at h123
  have sq_nonneg : ∀ t : Int, 0 ≤ t * t := by
    intro t; by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t by omega)
      have hsq : (-t) * (-t) = t * t := Int.neg_mul_neg t t
      omega
  have su := sq_nonneg u; have sv := sq_nonneg v; have sw := sq_nonneg w
  have bx_lo : 0 ≤ D * D - 4 * (u * u) := by
    have : 0 < (D + 2 * u) * (D - 2 * u) := Int.mul_pos hpu hmu
    have : (D + 2 * u) * (D - 2 * u) = D * D - 4 * (u * u) := by grind
    omega
  have by_lo : 0 ≤ D * D - 4 * (v * v) := by
    have : 0 < (D + 2 * v) * (D - 2 * v) := Int.mul_pos hpv hmv
    have : (D + 2 * v) * (D - 2 * v) = D * D - 4 * (v * v) := by grind
    omega
  have bz_lo : 0 ≤ D * D - 4 * (w * w) := by
    have : 0 < (D + 2 * w) * (D - 2 * w) := Int.mul_pos hpw hmw
    have : (D + 2 * w) * (D - 2 * w) = D * D - 4 * (w * w) := by grind
    omega
  have p12 : (D * D - 4 * (u * u)) * (D * D - 4 * (v * v)) ≤ (D * D) * (D * D) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) by_lo)
                 (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hD2))
  have p123 :
      ((D * D - 4 * (u * u)) * (D * D - 4 * (v * v))) * (D * D - 4 * (w * w))
      ≤ ((D * D) * (D * D)) * (D * D) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right p12 bz_lo)
                 (Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (Int.le_of_lt hD2) (Int.le_of_lt hD2)))
  omega

end Flt3Beta3
