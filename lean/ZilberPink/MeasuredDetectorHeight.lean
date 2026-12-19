import ZilberPink.AATComparison
import ZilberPink.LieSubpower

/-!
# Intrinsic height from a bounded line detector

A bound on one detecting line controls integral Lie
generators and hence every fixed tensor format.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ)

theorem uniform_pointHeight_of_detector (m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r), Polarized w a Q B →
      ∀ D : LineDetector (pointGroup w a B), D.m ≤ m → D.k ≤ k →
      ∀ H : ℝ, 0 ≤ H → (∀ s, ‖D.v s‖ ≤ H) → (pointBasisHeight w a B : ℝ) ≤ C*(1+H)^N := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  obtain ⟨C,N,hC,h⟩ := uniform_integral_lie_basis r m k
  obtain ⟨A,M,hA,ha⟩ := uniform_basisHeight_of_lie_span r t.1 t.2
  refine ⟨A*(1+C)^M,N*M,by positivity,?_⟩
  intro Q B hB D hm hk H hH hd
  obtain ⟨l,_,T,_,ht,hT⟩ := h (rational_pointGroup w a B hB.basis) D hm hk H hH hd
  refine (ha hB T ht _ (by positivity) hT).trans ?_
  rw [pow_mul,mul_assoc,← mul_pow]
  have hb : 1 + C*(1+H)^N ≤ (1+C)*(1+H)^N := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (le_add_of_nonneg_right hH)) le_rfl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb M) hA.le

end ZilberPink.Coordinates.Tensor

namespace ZilberPink.Coordinates.Variation

open Tensor Set
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (i : X)

theorem marked_height_of_detector (m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ Z : Subvariety X, ∀ y ∈ (Z : Set X), y ∈ V.patch i →
      V.dimPointLie y = V.data.g Z → ∀ D : LineDetector (V.markedGroup i y), D.m ≤ m → D.k ≤ k →
      ∀ H : ℝ, 0 ≤ H → (∀ s, ‖D.v s‖ ≤ H) → (V.intrinsicHeight Z : ℝ) ≤ C*(1+H)^N := by
  obtain ⟨d,hd,hL⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q i)
  obtain ⟨C,N,hC,h⟩ := uniform_pointHeight_of_detector V.weight V.label m k
  refine ⟨(d:ℝ)*C,N,by positivity,?_⟩
  intro Z y hy hi hm D h₁ h₂ H hH hD
  let e := V.transition hi (V.covers y)
  have he : e.act '' V.markedGroup y y = V.markedGroup i y :=
    e.pointGroup_eq (V.compatibility i y y hi (V.covers y))
  have hp := V.isometry i y y hi (V.covers y)
  have hB := (V.polarized y y (V.covers y)).of_rational_isometry (V.polarized i y hi) e hp
  have hg : pointGroup V.weight V.label (e.l * V.H y y) = V.markedGroup i y :=
    (e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans he
  have hb : pointBasisHeight V.weight V.label (e.l * V.H y y) = pointBasisHeight V.weight V.label (V.H i y) :=
    basisHeight_eq_of_pointGroup_eq hB (V.polarized i y hi) hg _ _
  have hl := (lengthBound_transport_iff e (V.transition_integral hi (V.covers y)) hp _).mp (hL (e.l * V.H y y))
  rw [hb] at hl
  have ht := V.intrinsicHeight_le Z ⟨y,hy,hm,hl⟩
  have hh := h _ _ (V.polarized i y hi) D h₁ h₂ H hH hD
  rw [mul_assoc]
  exact (Nat.cast_le.mpr ht).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

end ZilberPink.Coordinates.Variation
