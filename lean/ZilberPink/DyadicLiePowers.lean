import ZilberPink.DyadicLieInvariants
import ZilberPink.DyadicLieComparison
import ZilberPink.AtypicalLocusComparison

/-!
# Canonical dyadic detection on the ordinary powers

Comparison and detection for a supplied action imply detection
for the full local group. In the converse application to height
there is no need to supply representations or tensor comparisons.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor DyadicOrbit.MatrixRows DyadicOrbit.ShortRows DyadicOrbit.SubspaceDetection
noncomputable section

namespace PadicLie

theorem range_le_of_points {r p : ℕ} [Fact p.Prime] {G : Set (Mat r)} (hG : RationalGroup G)
    {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[p])
    (h : ∀ g, (τ g).map (algebraMap ℤ_[p] ℚ_[p]) ∈ RationalLocus.points ℚ_[p] G) :
    range τ ⊆ range (representation (group hG p)) := by
  rintro _ ⟨g,rfl⟩
  have ht : IsUnit (τ g) := IsUnit.map τ (isUnit_iff_exists_inv.mpr ⟨g⁻¹,by simp⟩)
  obtain ⟨t,he⟩ := ht
  have ht' : t ∈ group hG p := by
    change t.val.map (algebraMap ℤ_[p] ℚ_[p]) ∈ RationalLocus.points ℚ_[p] G
    rw [he]
    exact h g
  exact ⟨⟨t,ht'⟩,he⟩

end PadicLie

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

theorem GenericMark.equationsAgree {Y : Subvariety X} (s : V.GenericMark z Y) (d : ℕ) :
    EquationsAgree (PadicLie.representation s.dyadic) d s.group :=
  PadicLie.equationsAgree s.rational (isConnected_pointGroup _ _ s.polarized.basis).isPreconnected
    le_rfl (by simp) d

theorem detection_local_group (s : ∀ i, V.GenericMark z (Z i)) {m : ℕ → ℕ}
    {Γ : ℕ → Type} [∀ i, Group (Γ i)] {τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) ℤ_[2]}
    (hu : Tendsto u (I : Filter ℕ) atTop) (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i))
    (hc : ∀ᶠ i in (I : Filter ℕ), LineComparison (τ i) V.weight V.label (s i).frame V.rowDegree)
    (hd : InvariantDetection I u m (fun i => coefficientAction (τ i) V.rowDegree)) :
    InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (s i).dyadic) V.rowDegree) := by
  obtain ⟨F,J,_,ho⟩ := coefficient_basis_of_detection hu hm hd
  apply invariantDetection_of_equations (G := fun i => (s i).group) _ hd
  filter_upwards [hc,ho] with i hi hj
  exact ⟨PadicLie.range_le_of_points (s i).rational _ (hi.contained (s i).polarized),
    hi.agree (s i).polarized hj,(s i).equationsAgree _⟩

theorem HasHeightComparison.localGroup (h : V.HasHeightComparison) : V.HasLocalGroupDetection := by
  obtain ⟨z,h⟩ := h
  refine ⟨z,fun I u Z hi hu hz hc => ?_⟩
  obtain ⟨s,Γ,g,τ,ha,hb⟩ := h I u Z hi hu hz hc
  letI := g
  have hm := (clog_bounds hu).mono fun _ hh => hh.1
  exact ⟨s,fun i => Nat.clog 2 (u i),hm,detection_local_group s hu hm ha (hb.clog_detection hu)⟩

end Variation

open ModelObj

def ModelObj.LocalGroupPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    V.HasLocalGroupDetection ∧ V.MeasuredPatches ∧ (¬S.M.ClassicallyCompact → S.SectorComparison V Set.univ)

theorem ModelObj.ComparedPowers.localGroup {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    (h : B.ComparedPowers W) : B.LocalGroupPowers W :=
  fun i => ⟨(h i).1.localGroup,(h i).2⟩

theorem ModelObj.LocalGroupPowers.measured {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    (h : B.LocalGroupPowers W) : B.MeasuredPowers W := by
  intro i
  obtain ⟨hh,hp,hb⟩ := h i
  exact ⟨⟨hh.polynomial (origin.power B i).smooth,hp⟩,hb⟩

theorem arithmeticFiniteness_of_localGroupPowers
    (hr : RealizesMoving (fun B W => B.LocalGroupPowers W)) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_measuredLoops _ hg
  intro X _ _ n M hs r V hk hp hd hc hm
  obtain ⟨R,h⟩ := hr X n M hs r V hk hp hd hc hm
  exact ⟨R,h.measured⟩

end
end ZilberPink.Coordinates
