import ZilberPink.AATHeight
import ZilberPink.LieSubpower

/-!
# Bounding intrinsic height from integral Lie generators

The marking is arbitrary. Fix its rational polarization and
allow an arbitrary integral isometry on each generic fiber.
No coordinate bound on the isometries is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem intrinsicHeight_of_lie_span (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) →
      V.dimPointLie v = V.data.g Z → ∀ e : RationalChange r, e.integral →
      (∀ s t, pairing Q (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) →
      ∀ (hB : Polarized V.weight V.label Q (e.l * V.H v v)) (H : ℕ), PointLieSpanBound hB H →
        (V.intrinsicHeight Z : ℝ) ≤ C * (1 + (H : ℝ))^N := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  obtain ⟨d,hd,h⟩ := lengthBound_of_pointBasisHeight V.weight V.label Q
  obtain ⟨C,N,hC,hb⟩ := uniform_basisHeight_of_lie_span r t.1 t.2
  refine ⟨(d : ℝ)*C,N,by positivity,?_⟩
  rintro Z v hv hm e he hp hB H ⟨I,T,hspan,hT⟩
  let b := pointBasisHeight V.weight V.label (e.l * V.H v v)
  have hh : V.intrinsicHeight Z ≤ d*b := V.intrinsicHeight_le Z
    ⟨v,hv,hm,(lengthBound_transport_iff e he hp _).mp (h (e.l * V.H v v))⟩
  have h' : (b : ℝ) ≤ C * (1 + (H : ℝ))^N := hb hB T hspan (H : ℝ) (Nat.cast_nonneg _) hT
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))

theorem subpower_intrinsicHeight_of_lie_span {Q : Matrix (Fin r) (Fin r) ℚ}
    {l : Filter ℕ} {u H : ℕ → ℕ} {Z : ℕ → Subvariety X} (hu : Tendsto u l atTop) (hH : Subpower l H u)
    (h : ∀ᶠ a in l, ∃ v ∈ (Z a : Set X), V.dimPointLie v = V.data.g (Z a) ∧
      ∃ e : RationalChange r, e.integral ∧
        (∀ s t, pairing Q (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) ∧
        ∃ hB : Polarized V.weight V.label Q (e.l * V.H v v), PointLieSpanBound hB (H a)) :
    Subpower l (V.intrinsicHeight ∘ Z) u := by
  obtain ⟨C,N,_,hb⟩ := V.intrinsicHeight_of_lie_span Q
  apply hH.of_polynomial_le hu (C := C) (N := N)
  filter_upwards [h] with a ha
  obtain ⟨v,hv,hm,e,he,hp,hB,h⟩ := ha
  exact hb (Z a) v hv hm e he hp hB (H a) h

end ZilberPink.Coordinates.Variation
