import ZilberPink.TRAdjoint
import ZilberPink.MTVariationQuotient

/-!
# Rational group representations of local Hodge tori

One map of matrices in a pair of flat markings is required
throughout a neighborhood. It must be a regular rational
homomorphism on every source point group there and carry
the parametrized Hodge operators to the target operators.
No global homomorphism or equal-weight condition is needed.
-/

namespace ZilberPink.Coordinates

open Set
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)}

theorem MTQuotient.regularHom (P : MTQuotient r s) (hG : ∀ T ∈ G, P.Respects T) : RegularHom G P.l where
  regular i j := by
    change FrameRegular (fun T => ∑ k, (∑ l, P.q i l * T l k) * P.sectionMap k j)
    exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.const (P.q i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (P.sectionMap k j))
  one := P.l_one
  mul A ha B _ := P.l_mul (hG A ha) B
  map σ A _ := P.l_map σ A

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

def ChartRepresentation (i j : X) (φ : Mat r → Mat s) (x : X) : Prop :=
  x ∈ V.patch i ∧ x ∈ W.patch j ∧ RegularHom (V.markedGroup i x) φ ∧
    ∀ z : ℂ, z ≠ 0 → φ (torusOperator V.weight V.label (V.H i x) z) =
      torusOperator W.weight W.label (W.H j x) z

def LocalHodgeRepresentation : Prop :=
  ∀ x, ∃ i j φ, M.Near x (V.ChartRepresentation W i j φ)

variable {V W} {i j x : X} {φ : Mat r → Mat s}

theorem ChartRepresentation.of_group (hi : x ∈ V.patch i) (hj : x ∈ W.patch j)
    (hG : RationalGroup G) (hφ : RegularHom G φ) (ht : hodgeTorus V.weight V.label (V.H i x) ⊆ G)
    (he : ∀ z : ℂ, z ≠ 0 → φ (torusOperator V.weight V.label (V.H i x) z) =
      torusOperator W.weight W.label (W.H j x) z) : V.ChartRepresentation W i j φ x :=
  ⟨hi, hj, hφ.restrict (pointGroup_le _ _ _ hG ht), he⟩

theorem ChartRepresentation.projection (h : V.ChartRepresentation W i j φ x) :
    V.ChartProjection W i j (fderiv ℂ φ 1).toLinearMap x := by
  obtain ⟨hi, hj, hr, ht⟩ := h
  have hB := (V.polarized i x hi).basis
  have hC := (W.polarized j x hj).basis
  exact ⟨hi, hj, hr.map_lieSpace hB hC ht,
    hr.filtered_strict (V.markedGroup_rational hi) hB (torus_le_pointGroup _ _ _) ht hC⟩

theorem ChartQuotient.representation {P : MTQuotient r s} (h : V.ChartQuotient W i j P x)
    (hw : V.weight = W.weight) : V.ChartRepresentation W i j P.l x := by
  obtain ⟨hi, hj, hh⟩ := h
  refine ⟨hi, hj, P.regularHom (fun _ ht => hh.respects_pointGroup (V.polarized i x hi).basis ht), ?_⟩
  rw [← hw]
  exact fun _ hz => hh.l_torusOperator hz

theorem LocalHodgeQuotient.representation (h : V.LocalHodgeQuotient W) : V.LocalHodgeRepresentation W := by
  intro x
  obtain ⟨i, j, P, hp⟩ := h.2 x
  exact ⟨i, j, P.l, hp.mono fun _ h' => h'.representation h.1⟩

end Variation
end ZilberPink.Coordinates
