/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/PaperStatements/LogLValueBounds.lean
  PseudoPrime/LLS/PaperStatements/LogLValueParityBounds.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the lemmas are restated for `ζ(1+it)` (the height `t` in place of the modulus `q`, the
archimedean terms of `ζ(s+it)` in place of the parity correction of a Dirichlet character).
-/
import LittlewoodZetaOne.Defs

/-!
# Elimination of the zero mass: from the analytic core to ZetaLogShape

LLS §5.1–5.2 for ζ(1+it), following PseudoPrime/LLS/PaperStatements/LogLValueBounds.lean
step by step. The Dirichlet parity correction is replaced by the archimedean defects
δ = ½ log(t/π) - gammaTerm t ≥ 1/4 and δ₀ = ½ log(t/π) - gammaTerm₀ t ∈ [1/4, 1].
-/

open Complex

namespace LittlewoodZetaOne.Parts.LogShape

open PseudoPrime PseudoPrime.LLS PseudoPrime.LLS.PaperStatements
open PseudoPrime.AnalyticNumberTheory.Arithmetic

/-! ## Copied private lemmas
adapted from PseudoPrime/LLS/PaperStatements/LogLValueBounds.lean and LogLValueParityBounds.lean
(mizar/PseudoPrimeLean, Apache-2.0) -/

/-- adapted from PseudoPrime/LLS/PaperStatements/LogLValueBounds.lean
(mizar/PseudoPrimeLean, Apache-2.0) -/
theorem reciprocal_factor_bounds {x θ : ℝ} (hx : 1 < x) (hθ : |θ| ≤ 1) :
    (1 - 1 / Real.sqrt x) ^ 2 ≤ 1 + 2 * θ / Real.sqrt x + 1 / x ∧
      1 + 2 * θ / Real.sqrt x + 1 / x ≤ (1 + 1 / Real.sqrt x) ^ 2 := by
  have h :=
    mul_le_mul_of_nonneg_left (abs_le.mp hθ).1
      (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num only) (Real.sqrt_nonneg x))
  have h' :=
    mul_le_mul_of_nonneg_left (abs_le.mp hθ).2
      (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num only) (Real.sqrt_nonneg x))
  have hs : (1 / Real.sqrt x) ^ 2 = 1 / x := by
    rw [div_pow, one_pow, Real.sq_sqrt (zero_lt_one.trans hx).le]
  simp only [div_eq_mul_inv, one_mul] at h h' hs ⊢
  constructor <;> nlinarith only [h, h', hs]

/-- adapted from PseudoPrime/LLS/PaperStatements/LogLValueBounds.lean
(mizar/PseudoPrimeLean, Apache-2.0) -/
theorem reciprocal_mass_bounds {x b R θ : ℝ} (hx : 1 < x) (hb : 0 ≤ b) (hθ : |θ| ≤ 1)
    (he : b = (1 + 2 * θ / Real.sqrt x + 1 / x)⁻¹ * R) :
    R / (1 + 1 / Real.sqrt x) ^ 2 ≤ b ∧ b ≤ R / (1 - 1 / Real.sqrt x) ^ 2 := by
  have hs : 1 < Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hx
  have hm : 0 < (1 - 1 / Real.sqrt x) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hs)).mpr hs))
  have hp : 0 < (1 + 1 / Real.sqrt x) ^ 2 :=
    sq_pos_of_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (Real.sqrt_nonneg x)))
  have hreal : (1 + 2 * θ / Real.sqrt x + 1 / x) * b = R := by
    rw [he, mul_inv_cancel_left₀ (reciprocalErrorFactor_pos hx hθ).ne']
  have hc := reciprocal_factor_bounds hx hθ
  constructor
  · apply (div_le_iff₀ hp).mpr
    nlinarith only [hreal, mul_le_mul_of_nonneg_right hc.2 hb]
  · apply (le_div_iff₀ hm).mpr
    nlinarith only [hreal, mul_le_mul_of_nonneg_right hc.1 hb]

/-- adapted from lower_parity_coefficient_bounds in
PseudoPrime/LLS/PaperStatements/LogLValueParityBounds.lean (mizar/PseudoPrimeLean, Apache-2.0) -/
theorem lower_coefficient_bounds (y l : ℝ) (hy : 10 ≤ y) (hl : 2 ≤ l) :
    ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2) ≤ 110 / (81 * l) ∧
      2 / (y * l) ≤ ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2) - 1 / l := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl0 : 0 < l := by linarith only [hl]
  have hi : 0 ≤ 1 / y := div_nonneg (by norm_num only) hy0.le
  have hib : 1 / y ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num only) hy
  have hd : 81 / 100 ≤ (1 - 1 / y) ^ 2 := by nlinarith only [hi, hib]
  have hd0 : 0 < (1 - 1 / y) ^ 2 := lt_of_lt_of_le (by norm_num only) hd
  have hc : 1 / l + 2 / (y * l ^ 2) ≤ 11 / (10 * l) := by
    field_simp [ne_of_gt hy0, ne_of_gt hl0]
    nlinarith only [hy, hl, mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hl)]
  constructor
  · have h :=
      (div_le_div_of_nonneg_right hc hd0.le).trans
        (div_le_div_of_nonneg_left
          (div_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hl0.le))
          (by norm_num only : (0 : ℝ) < 81 / 100) hd)
    convert h using 1
    field_simp [ne_of_gt hl0]
    norm_num only
  · have hm : (1 / l) / (1 - 1 / y) ^ 2 ≤ (1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2 :=
      div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg (by norm_num only) (mul_nonneg hy0.le (sq_nonneg _))))
        hd0.le
    have hb : 2 / (y * l) ≤ (1 / l) / (1 - 1 / y) ^ 2 - 1 / l := by
      have hym : y - 1 ≠ 0 := ne_of_gt (by linarith only [hy] : 0 < y - 1)
      field_simp [ne_of_gt hy0, ne_of_gt hl0, hym]
      apply (le_div_iff₀ (sq_pos_of_ne_zero hym)).mpr
      nlinarith only [hy]
    linarith only [hm, hb]

/-! ## The zero mass (LLS Lemma 2.3 at s₀, from (Z0) + (Z2)) -/

/-- Analogue of character_zeroMass_bounds: from (Z0) and (Z2),
Z (1/2 + θ/√x + 1/(2x)) = G - G₀/x - Re recSum - e, hence the two-sided bound for Z. -/
theorem zeroMass_bounds {t x Z : ℝ} (hx : 2 ≤ x) (hZ : 0 ≤ Z) (h0 : CoreZ0 t Z)
    (h2 : CoreZ2 t Z) :
    ∃ e : ℝ, |e| ≤ 2 / t ^ 2 + 2 / x ^ 3 ∧
      2 * (gammaTerm t - gammaTerm₀ t / x - (recSum t x).re - e) / (1 + 1 / Real.sqrt x) ^ 2 ≤ Z ∧
      Z ≤ 2 * (gammaTerm t - gammaTerm₀ t / x - (recSum t x).re - e) / (1 - 1 / Real.sqrt x) ^ 2 := by
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num only) hx
  obtain ⟨θ, e, hθ, he, h⟩ := h2 x hx
  unfold CoreZ0 at h0
  rw [h0] at h
  have hF := reciprocalErrorFactor_pos hx1 hθ
  have hFZ :
      (1 + 2 * θ / Real.sqrt x + 1 / x) * Z =
        2 * (gammaTerm t - gammaTerm₀ t / x - (recSum t x).re - e) := by
    linear_combination (-2 : ℝ) * h
  have hZe :
      Z = (1 + 2 * θ / Real.sqrt x + 1 / x)⁻¹ *
        (2 * (gammaTerm t - gammaTerm₀ t / x - (recSum t x).re - e)) := by
    rw [← hFZ, inv_mul_cancel_left₀ hF.ne']
  exact ⟨e, he, reciprocal_mass_bounds hx1 hZ hθ hZe⟩

/-! ## Real algebra -/

/-- Upper bound, abstract form (no square roots or logarithms). -/
theorem upper_core {x l Lq T U v S R G G₀ Z e E₁ T' W c D : ℝ}
    (hx : 0 < x) (hc : 0 ≤ c) (hD : 1 ≤ D) (hE : 0 ≤ E₁)
    (hgain : E₁ ≤ 1 / 4 * (1 / l - c))
    (hG : G ≤ Lq / 2 - 1 / 4) (hG₀ : G₀ ≤ Lq / 2 - 1 / 4) (he : |e| ≤ 1 / (10 * x))
    (hmass : 2 * (G - G₀ / x - R - e) / D ≤ Z)
    (ha : v ≤ S + G / l - c * (Z / 2) + E₁)
    (hST : S ≤ T') (hT : T' ≤ T) (hRW : |R| ≤ W) (hWU : W ≤ U) :
    v ≤ T + Lq / (2 * l) - c * ((1 / 2 * (1 - 1 / x) * Lq - U) / D) := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hm := mul_le_mul_of_nonneg_left hmass hc
  have hq0 : 0 ≤ c / D := div_nonneg hc hD0.le
  have hqc : c / D ≤ c := div_le_self hc hD
  have hRU : R ≤ U := (le_abs_self R).trans (hRW.trans hWU)
  have h2 := mul_le_mul_of_nonneg_left hRU hq0
  have hw : 0 ≤ (Lq / 2 - G₀) / x - e := by
    have h1 : 1 / 4 / x ≤ (Lq / 2 - G₀) / x :=
      div_le_div_of_nonneg_right (by linarith only [hG₀]) hx.le
    have e1 : 1 / 4 / x = 1 / 4 * (1 / x) := by ring
    have e2 : 1 / (10 * x) = 1 / 10 * (1 / x) := by ring
    have hp : 0 < 1 / x := one_div_pos.mpr hx
    linarith only [h1, e1, e2, hp, he, le_abs_self e]
  have h3 := mul_nonneg hq0 hw
  have h4 : 1 / 4 * (1 / l - c) ≤ (Lq / 2 - G) * (1 / l - c / D) :=
    mul_le_mul (by linarith only [hG]) (by linarith only [hqc]) (by linarith only [hgain, hE])
      (by linarith only [hG])
  linear_combination ha + (1 / 2 : ℝ) * hm + h2 + h3 + h4 + hgain + hST + hT

/-- Lower bound, abstract form (no square roots or logarithms). -/
theorem lower_core {x l Lq T U v S R G G₀ e E₁ T' W K P SQ sl : ℝ}
    (hx : 0 < x) (hl0 : 0 < l) (hK1 : 0 ≤ K - 1 / l)
    (hG : G ≤ Lq / 2 - 1 / 4) (hG₀ : Lq / 2 - 1 ≤ G₀) (he : |e| ≤ 1 / (10 * x))
    (hgain : K * (11 / (10 * x)) + E₁ ≤ 1 / 4 * (K - 1 / l))
    (ha : S + G / l - K * (G - G₀ / x - R - e) - E₁ ≤ v)
    (hlow : -T' - W / l + SQ - R / l ≤ S) (hSQ : P - sl ≤ SQ) (hT : T' ≤ T) (hRW : |R| ≤ W)
    (hWU : W ≤ U) :
    -T + P - sl + Lq / (2 * l) - K * (1 / 2 * (1 - 1 / x) * Lq + U) ≤ v := by
  have hK0 : 0 ≤ K := by linarith only [hK1, one_div_pos.mpr hl0]
  have hRW' : -W ≤ R := (abs_le.mp hRW).1
  have h1 := mul_le_mul_of_nonneg_left hRW' hK1
  have h2 := mul_le_mul_of_nonneg_left hWU hK0
  have hw : (Lq / 2 - G₀) / x - e ≤ 11 / (10 * x) := by
    have h1 : (Lq / 2 - G₀) / x ≤ 1 / x :=
      div_le_div_of_nonneg_right (by linarith only [hG₀]) hx.le
    have e2 : 1 / (10 * x) = 1 / 10 * (1 / x) := by ring
    have e3 : 11 / (10 * x) = 11 / 10 * (1 / x) := by ring
    linarith only [h1, e2, e3, he, neg_abs_le e]
  have h3 := mul_le_mul_of_nonneg_left hw hK0
  have h4 : 1 / 4 * (K - 1 / l) ≤ (Lq / 2 - G) * (K - 1 / l) :=
    mul_le_mul_of_nonneg_right (by linarith only [hG]) hK1
  linear_combination ha + hlow + h1 + h2 + h3 + h4 + hgain + hSQ + hT

/-- Upper bound in the shape of ZetaLogShape (y = √x, l = log x). -/
theorem shape_upper {x y l Lq T U v S R G G₀ Z θ₁ e₁ e T' W : ℝ}
    (hy : 10 ≤ y) (hyx : y ^ 2 = x) (hl : 2 ≤ l) (hZ : 0 ≤ Z)
    (hG : G ≤ Lq / 2 - 1 / 4) (hG₀ : G₀ ≤ Lq / 2 - 1 / 4) (he : |e| ≤ 1 / (10 * x))
    (he₁ : |e₁| ≤ 4 / (x * l ^ 2))
    (hmass : 2 * (G - G₀ / x - R - e) / (1 + 1 / y) ^ 2 ≤ Z) (hθ₁ : |θ₁| ≤ 1)
    (hv : v = S + G / l - (1 / (2 * l) + θ₁ / (y * l ^ 2)) * Z + e₁)
    (hST : S ≤ T') (hT : T' ≤ T) (hRW : |R| ≤ W) (hWU : W ≤ U) :
    v ≤ T + Lq / (2 * l) -
      (1 / l - 2 / (y * l ^ 2)) * ((1 / 2 * (1 - 1 / x) * Lq - U) / (1 + 1 / y) ^ 2) := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl0 : 0 < l := by linarith only [hl]
  have hx0 : 0 < x := by rw [← hyx]; exact sq_pos_of_pos hy0
  have hd0 : 0 ≤ 1 / (y * l ^ 2) := div_nonneg zero_le_one (mul_nonneg hy0.le (sq_nonneg l))
  have hc : 0 ≤ 1 / l - 2 / (y * l ^ 2) := by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (mul_pos hy0 (sq_pos_of_pos hl0)) hl0).mpr
    nlinarith only [hy, hl, mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hl)]
  have hi : 0 ≤ 1 / y := div_nonneg zero_le_one hy0.le
  have hD : 1 ≤ (1 + 1 / y) ^ 2 := by nlinarith only [hi]
  have hE : 0 ≤ 4 / (x * l ^ 2) := (abs_nonneg e₁).trans he₁
  have hgain : 4 / (x * l ^ 2) ≤ 1 / 4 * (1 / l - (1 / l - 2 / (y * l ^ 2))) := by
    have e1 : 1 / 4 * (1 / l - (1 / l - 2 / (y * l ^ 2))) = 1 / (2 * y * l ^ 2) := by ring
    rw [e1, ← hyx]
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hy0) (sq_pos_of_pos hl0))
      (mul_pos (mul_pos (by norm_num only) hy0) (sq_pos_of_pos hl0))).mpr
    nlinarith only [mul_nonneg (mul_nonneg hy0.le (sq_nonneg l)) (show 0 ≤ y - 8 by linarith only [hy])]
  have h1 : 0 ≤ (1 + θ₁) * (Z * (1 / (y * l ^ 2))) :=
    mul_nonneg (by linarith only [(abs_le.mp hθ₁).1]) (mul_nonneg hZ hd0)
  have ha : v ≤ S + G / l - (1 / l - 2 / (y * l ^ 2)) * (Z / 2) + 4 / (x * l ^ 2) := by
    rw [hv]
    linear_combination h1 + le_abs_self e₁ + he₁
  exact upper_core hx0 hc hD hE hgain hG hG₀ he hmass ha hST hT hRW hWU

/-- Lower bound in the shape of ZetaLogShape (y = √x, l = log x). -/
theorem shape_lower {x y l Lq T U v S R G G₀ Z θ₁ e₁ e T' W P SQ : ℝ}
    (hy : 10 ≤ y) (hyx : y ^ 2 = x) (hl : 2 ≤ l) (hZ : 0 ≤ Z)
    (hG : G ≤ Lq / 2 - 1 / 4) (hG₀ : Lq / 2 - 1 ≤ G₀) (he : |e| ≤ 1 / (10 * x))
    (he₁ : |e₁| ≤ 4 / (x * l ^ 2))
    (hmass : Z ≤ 2 * (G - G₀ / x - R - e) / (1 - 1 / y) ^ 2) (hθ₁ : |θ₁| ≤ 1)
    (hv : v = S + G / l - (1 / (2 * l) + θ₁ / (y * l ^ 2)) * Z + e₁)
    (hlow : -T' - W / l + SQ - R / l ≤ S) (hSQ : P - 3 / (2 * y) ≤ SQ) (hT : T' ≤ T)
    (hRW : |R| ≤ W) (hWU : W ≤ U) :
    -T + P - 3 / (2 * y) + Lq / (2 * l) -
        ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2) * (1 / 2 * (1 - 1 / x) * Lq + U) ≤ v := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl0 : 0 < l := by linarith only [hl]
  have hx0 : 0 < x := by rw [← hyx]; exact sq_pos_of_pos hy0
  have hd0 : 0 ≤ 1 / (y * l ^ 2) := div_nonneg zero_le_one (mul_nonneg hy0.le (sq_nonneg l))
  have hc' : 0 ≤ 1 / l + 2 / (y * l ^ 2) :=
    add_nonneg (div_nonneg zero_le_one hl0.le)
      (div_nonneg (by norm_num only) (mul_nonneg hy0.le (sq_nonneg l)))
  obtain ⟨hKu, hKl⟩ := lower_coefficient_bounds y l hy hl
  have hK1 : 0 ≤ (1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2 - 1 / l :=
    (div_nonneg (by norm_num only) (mul_nonneg hy0.le hl0.le)).trans hKl
  have hgain :
      (1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2 * (11 / (10 * x)) + 4 / (x * l ^ 2) ≤
        1 / 4 * ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2 - 1 / l) := by
    have hp : (0 : ℝ) ≤ 11 / (10 * x) := div_nonneg (by norm_num only) (by linarith only [hx0])
    have hm := mul_le_mul_of_nonneg_right hKu hp
    have hr1 : 110 / (81 * l) * (11 / (10 * x)) = 121 / (81 * y ^ 2 * l) := by
      rw [← hyx]; field_simp [ne_of_gt hy0, ne_of_gt hl0]; norm_num only
    have herr : 4 / (x * l ^ 2) ≤ 2 / (y ^ 2 * l) := by
      rw [← hyx]
      apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hy0) (sq_pos_of_pos hl0))
        (mul_pos (sq_pos_of_pos hy0) hl0)).mpr
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg y) hl0.le) (sub_nonneg.mpr hl)]
    have hr : 121 / (81 * y ^ 2 * l) + 2 / (y ^ 2 * l) ≤ 1 / 4 * (2 / (y * l)) := by
      have e1 : 121 / (81 * y ^ 2 * l) = 121 / 81 * (1 / (y ^ 2 * l)) := by ring
      have e2 : 2 / (y ^ 2 * l) = 2 * (1 / (y ^ 2 * l)) := by ring
      have e3 : 1 / 4 * (2 / (y * l)) = y / 2 * (1 / (y ^ 2 * l)) := by
        field_simp [ne_of_gt hy0, ne_of_gt hl0]
        norm_num only
      have hp' : 0 ≤ 1 / (y ^ 2 * l) := div_nonneg zero_le_one (mul_nonneg (sq_nonneg y) hl0.le)
      rw [e1, e2, e3]
      nlinarith only [mul_nonneg hp' (show 0 ≤ y - 10 by linarith only [hy]), hp']
    linarith only [hm, hr1, herr, hr, hKl]
  have hm := mul_le_mul_of_nonneg_left hmass hc'
  have h1 : 0 ≤ (1 - θ₁) * (Z * (1 / (y * l ^ 2))) :=
    mul_nonneg (by linarith only [(abs_le.mp hθ₁).2]) (mul_nonneg hZ hd0)
  have ha :
      S + G / l - (1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2 * (G - G₀ / x - R - e) -
          4 / (x * l ^ 2) ≤ v := by
    rw [hv]
    linear_combination h1 + neg_abs_le e₁ + he₁ + (1 / 2 : ℝ) * hm
  exact lower_core hx0 hl0 hK1 hG hG₀ he hgain ha hlow hSQ hT hRW hWU

/-! ## Main statement -/

/-- **Elimination of the zero mass** (LLS §5.1–5.2 for ζ(1+it)): the analytic core, the crude
gamma bounds and the twisted-sum comparisons give the two-sided bound ZetaLogShape t x. -/
theorem zetaLogShape (hRH : RiemannHypothesis) {t x : ℝ} (ht : 10 ^ 10 ≤ t) (hx : 100 ≤ x)
    (hxt : x ≤ t) (hcore : AnalyticCore t) (hΓ : GammaBounds t) (hS : TwistSumBounds t x) :
    ZetaLogShape t x := by
  obtain ⟨Z, hZ, h0, h1, h2⟩ := hcore
  obtain ⟨hG, hG₀l, hG₀u⟩ := hΓ
  obtain ⟨hST, hRW, hlow⟩ := hS
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num only) hx
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num only) hx
  have hx2 : 2 ≤ x := le_trans (by norm_num only) hx
  have ht100 : (100 : ℝ) ≤ t := le_trans (by norm_num only) ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num only) ht100
  obtain ⟨θ₁, e₁, hθ₁, he₁, hv⟩ := h1 x hx2
  obtain ⟨e, he, hmL, hmU⟩ := zeroMass_bounds hx2 hZ h0 h2
  obtain ⟨hy, hl, -⟩ := sqrt_log_cutoff_bounds x hx
  have hyx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hl0 : 0 < Real.log x := by linarith only [hl]
  have hT := (abs_le.mp (abs_logLValueSum_error_le hRH hx1)).2
  have hU := reciprocalWeightedMangoldtSum_le_explicit hRH hx1
  have hsq := two_mul_squareMangoldtCorrection_eq x
  have hs := squareMangoldtCorrectionLoss_le x hx
  have htt : 100 * x ≤ t ^ 2 := by nlinarith only [ht100, hxt, hx0, ht0]
  have he' : |e| ≤ 1 / (10 * x) := by
    have h1 : 2 / t ^ 2 ≤ 1 / (50 * x) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos ht0) (by linarith only [hx0])).mpr
      linarith only [htt]
    have h2 : 2 / x ^ 3 ≤ 1 / (50 * x) := by
      apply (div_le_div_iff₀ (pow_pos hx0 3) (by linarith only [hx0])).mpr
      nlinarith only [mul_nonneg hx0.le (show 0 ≤ x ^ 2 - 100 by nlinarith only [hx])]
    have e1 : 1 / (50 * x) = 1 / 50 * (1 / x) := by ring
    have e2 : 1 / (10 * x) = 1 / 10 * (1 / x) := by ring
    have hp : 0 < 1 / x := one_div_pos.mpr hx0
    linarith only [he, h1, h2, e1, e2, hp]
  have he₁' : |e₁| ≤ 4 / (x * Real.log x ^ 2) := by
    have h1 : 2 / (t ^ 2 * Real.log x ^ 2) ≤ 2 / (x * Real.log x ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num only) (mul_pos hx0 (sq_pos_of_pos hl0))
        (mul_le_mul_of_nonneg_right (by nlinarith only [htt, hx0]) (sq_nonneg _))
    have e1 : 4 / (x * Real.log x ^ 2) = 2 / (x * Real.log x ^ 2) + 2 / (x * Real.log x ^ 2) := by
      ring
    linarith only [he₁, h1, e1]
  refine ⟨?_, ?_⟩
  · exact shape_upper hy hyx hl hZ hG hG₀u he' he₁' hmL hθ₁ hv hST (by linarith only [hT]) hRW hU
  · exact shape_lower hy hyx hl hZ hG hG₀l he' he₁' hmU hθ₁ hv hlow
      (by linarith only [hsq, hs]) (by linarith only [hT]) hRW hU

end LittlewoodZetaOne.Parts.LogShape

#print axioms LittlewoodZetaOne.Parts.LogShape.zetaLogShape
