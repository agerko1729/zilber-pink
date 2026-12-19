import ZilberPink.DyadicIndexHeight
import ZilberPink.AATCompact
import ZilberPink.SMChosen

/-!
# Intrinsic and marked heights on a compact base

All subvarieties can be marked at one reference polarization.
A finite collection of local markings gives a uniform linear
bound by the intrinsic height. No arithmetic stability of the
ambient model is needed for this comparison.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

private theorem mark_in_patch {Z : Subvariety X} {i y : X} (hy : y ∈ (Z : Set X))
    (hm : V.dimPointLie y = V.data.g Z) (hi : y ∈ (V.based hs z).patch i) :
    ∃ s : V.GenericMark z Z, s.group = (V.based hs z).markedGroup i y := by
  obtain ⟨γ,hγ⟩ := V.exists_transition_path hi (V.mem_connectedPatch y)
  obtain ⟨η,hη⟩ := V.exists_referenceTransport z i
  let s : V.GenericMark z Z := ⟨y,hy,hm,V.transportChange (γ.trans η),V.transportChange_integral _,
    V.transportChange_isometry _⟩
  refine ⟨s,?_⟩
  change pointGroup V.weight V.label ((V.transportChange (γ.trans η)).l * V.H y y) =
    pointGroup V.weight V.label ((V.based hs z).H i y)
  rw [V.based_H,V.transportChange_trans_mul,hγ,hη,RationalChange.mul_l,mul_assoc]
  let e := V.referenceTransport z i
  let a := V.transition (V.connectedPatch_subset i hi) (V.covers y)
  have he (B : Mat r) : e.act '' pointGroup V.weight V.label B =
      pointGroup V.weight V.label (e.l * B) :=
    e.pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm
  have ha : pointGroup V.weight V.label (a.l * V.H y y) = V.markedGroup i y :=
    (a.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans
      (a.pointGroup_eq (V.compatibility i y y (V.connectedPatch_subset i hi) (V.covers y)))
  change pointGroup _ _ (e.l * (a.l * _)) = pointGroup _ _ (e.l * _)
  exact (he _).symm.trans ((congrArg (e.act '' ·) ha).trans (he _))

include hs in
theorem compact_reference_height (hk : M.ClassicallyCompact) :
    ∃ C : ℕ, ∀ Z : Subvariety X, ∃ s : V.GenericMark z Z, s.height ≤ C * V.intrinsicHeight Z := by
  classical
  let W := V.based hs z
  let P := fun (C : ℕ) (y : X) => ∀ (Z : Subvariety X), y ∈ (Z : Set X) → V.dimPointLie y = V.data.g Z →
    ∃ s : V.GenericMark z Z, s.height ≤ C * V.intrinsicHeight Z
  have h (i : X) : ∃ C, M.Near i (P C) := by
    obtain ⟨C,hC⟩ := W.near_basisHeight_of_lengthBound hs (W.covers i)
    refine ⟨C,((W.openPatch i i (W.covers i)).and hC).mono ?_⟩
    intro y hy Z hZ hm
    obtain ⟨s,hg⟩ := V.mark_in_patch hs z hZ hm hy.1
    have hq : W.Q i = V.Q z := V.based_Q hs z i
    have hl := (V.intrinsicBound_transport_iff hs s.mem s.generic s.e s.integral s.isometry _).mp
      (V.intrinsicHeight_spec Z)
    rw [hq] at hy
    exact ⟨s,hy.2 s.frame s.polarized hg.ge _ hl⟩
  choose c hc using h
  obtain ⟨S,hS⟩ := hk (fun i => {x | M.Near x (P (c i))}) (fun i => (hc i).near)
  refine ⟨S.sup c,fun Z => ?_⟩
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest Z).1
  obtain ⟨i,hi,he⟩ := hS y
  change M.Near y (P (c i)) at he
  obtain ⟨s,hs'⟩ := he.self Z hy hm
  exact ⟨s,hs'.trans (Nat.mul_le_mul_right _ (Finset.le_sup hi))⟩

include hs in
theorem hasLocalGroupDetection_iff_compact (hk : M.ClassicallyCompact) :
    V.HasLocalGroupDetection ↔ ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := by
  refine ⟨fun h => h.polynomial hs,?_⟩
  rintro ⟨N,hN⟩
  let z := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨C,hC⟩ := V.compact_reference_height hs z hk
  apply PolynomialMarkedHeight.localGroup
  refine ⟨z,C+N,fun Z hZ => ?_⟩
  obtain ⟨s,he⟩ := hC Z
  refine ⟨s,he.trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)) (hN Z hZ)

end
end ZilberPink.Coordinates.Variation
