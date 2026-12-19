import ZilberPink.DyadicLieDensity
import ZilberPink.ACGCompare
import ZilberPink.MTConnected

/-!
# Exact comparison for the integral local group of a Hodge structure

The natural action of the local group at two, or any finite-index
subgroup, agrees on equations in every degree and on rational
tensor lines of every format. The remaining precision and height
tests on such an action are separate quantitative conditions.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set MatrixWords Tensor DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} {H : Subgroup (IntegralUnit r 2)}

theorem equationsAgree (hG : RationalGroup G) (hc : IsPreconnected G)
    (hH : H ≤ group hG 2) (hi : H.relIndex (group hG 2) ≠ 0) (d : ℕ) :
    EquationsAgree (representation H) d G := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  intro p
  rw [agree_range _ f d p]
  refine ⟨fun h T hT => ?_,fun h T hT => h T (range_subset hG hH f hT)⟩
  rw [← MvPolynomial.eval_map]
  apply (dense hG hc hi f hT).2
  intro B hB
  rw [MvPolynomial.eval_map]
  exact h B hB

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem stable_iff_hodge (hB : Polarized w a Q B)
    (hH : H ≤ group (rational_pointGroup w a B hB.basis) 2)
    (hi : H.relIndex (group (rational_pointGroup w a B hB.basis) 2) ≠ 0) (D : LineDetector G) :
    D.IsStable (representation H) ↔ D.IsHodge w a B := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  let hG := rational_pointGroup w a B hB.basis
  have hd := dense hG (isConnected_pointGroup w a hB.basis).isPreconnected hi f
  rw [D.isStable_iff _ f,D.isHodge_iff hB]
  exact ⟨fun h _ hT => D.rational.mem_of_affine (affine_mono h (hd hT).2) (hd hT).1,
    fun h => (range_subset hG hH f).trans h⟩

theorem lineComparison (hB : Polarized w a Q B)
    (hH : H ≤ group (rational_pointGroup w a B hB.basis) 2)
    (hi : H.relIndex (group (rational_pointGroup w a B hB.basis) 2) ≠ 0) (d : ℕ) :
    LineComparison (representation H) w a B d :=
  ⟨fun _ D _ _ => (stable_iff_hodge hB hH hi D).mpr,fun _ D _ _ => (stable_iff_hodge hB hH hi D).mp⟩

end
end ZilberPink.Coordinates.PadicLie

namespace ZilberPink.Coordinates.Variation

open Filter Set DyadicOrbit.MatrixRows DyadicOrbit.ShortRows DyadicOrbit.SubspaceDetection
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

def GenericMark.dyadic {Y : Subvariety X} (s : V.GenericMark z Y) : Subgroup (PadicLie.IntegralUnit r 2) :=
  PadicLie.group s.rational 2

theorem detectedMarkings_of_local_group (s : ∀ i, V.GenericMark z (Z i))
    (H : ℕ → Subgroup (PadicLie.IntegralUnit r 2))
    (hH : ∀ᶠ i in (I : Filter ℕ), H i ≤ (s i).dyadic ∧ (H i).relIndex (s i).dyadic ≠ 0)
    {m : ℕ → ℕ} (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i))
    (hd : InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (H i)) V.rowDegree)) :
    V.DetectedMarkings z I u Z := by
  refine ⟨s,fun i => ↥(H i),inferInstance,fun i => PadicLie.representation (H i),m,hm,?_,hd⟩
  filter_upwards [hH] with i hi
  exact PadicLie.equationsAgree (s i).rational (isConnected_pointGroup _ _ (s i).polarized.basis).isPreconnected
    hi.1 hi.2 _

theorem comparedMarkings_of_local_group (s : ∀ i, V.GenericMark z (Z i))
    (H : ℕ → Subgroup (PadicLie.IntegralUnit r 2))
    (hH : ∀ᶠ i in (I : Filter ℕ), H i ≤ (s i).dyadic ∧ (H i).relIndex (s i).dyadic ≠ 0)
    (hd : MarkerComparison I u (fun i => coefficientAction (PadicLie.representation (H i)) V.rowDegree)) :
    V.ComparedMarkings z I u Z := by
  refine ⟨s,fun i => ↥(H i),inferInstance,fun i => PadicLie.representation (H i),?_,hd⟩
  filter_upwards [hH] with i hi
  exact PadicLie.lineComparison (s i).polarized hi.1 hi.2 _

def HasLocalGroupDetection (V : Variation M r) : Prop :=
  ∃ z : X, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
    (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    Subpower I (M.chartCost ∘ Z) u →
    ∃ (s : ∀ i, V.GenericMark z (Z i)) (m : ℕ → ℕ),
      (∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) ∧
      InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (s i).dyadic) V.rowDegree)

theorem HasLocalGroupDetection.detection (h : V.HasLocalGroupDetection) : V.HasHeightDetection := by
  obtain ⟨z,h⟩ := h
  refine ⟨z,fun I u Z hi hu hz hc => ?_⟩
  obtain ⟨s,m,hm,hd⟩ := h I u Z hi hu hz hc
  exact detectedMarkings_of_local_group s (fun i => (s i).dyadic)
    (Eventually.of_forall fun i => ⟨le_rfl,by simp⟩) hm hd

theorem HasLocalGroupDetection.polynomial (h : V.HasLocalGroupDetection) (hs : M.Smooth) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := h.detection.polynomial hs

end
end ZilberPink.Coordinates.Variation
