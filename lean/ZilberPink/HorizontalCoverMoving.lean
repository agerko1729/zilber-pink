import ZilberPink.HorizontalCoverRetraction
import ZilberPink.SpreadInduction

/-!
# Horizontal moving extensions on covers of stable models

The subgroup retracts onto the fiber group. Its action
already has integral matrices in the original coordinates,
and agrees with the unique bracket-preserving extension.
-/

namespace ZilberPink.Coordinates

open Function Set Arithmetic
noncomputable section

namespace FaithfulSpread.DeckRetraction

variable {A : ModelObj} {z : A.X} {D : FaithfulSpread A z} (R : D.DeckRetraction)
    {r : ℕ} {V : Variation A.M r} (E : V.MonodromySplit A.smooth z)

theorem image_mem (g : R.H) : R.ρ E.moving.variation g ∈ range (D.rational E.moving.variation) := by
  rw [D.range_rational]
  exact mem_range_self (R.π g)

theorem exists_horizontal :
    ∃ L : D.MovingLift E, L.H = R.H ∧ L.marking.e = 1 ∧ L.HasFlags := by
  let W := E.moving.variation
  let σ := D.rational W
  let τ := R.ρ W
  obtain ⟨B,hB⟩ := W.exists_integral_monodromy_matrices z
  have he := (D.range_rational W).trans (W.integerPi_cast_range z ℚ B hB)
  obtain ⟨X,hu,_⟩ := E.rational_extension B hB (insideRep σ R.H)
    ((insideRep_range σ R.H R.contains).trans he) (insideRep_invariant σ R.H (R.stabilizes W))
  have hb (g : R.H) : E.E.PreservesBracket (τ g) := by
    obtain ⟨a,ha⟩ := R.image_mem E g
    let b : D.geometric.subgroupOf R.H := ⟨⟨a.val,R.contains a.property⟩,a.property⟩
    have h := X.matrixAction_preserves b.val
    rw [X.matrixAction_restricts] at h
    change E.E.PreservesBracket (D.rational E.moving.variation a) at h
    rw [ha] at h
    exact h
  let Y : E.AdjointExtension (insideRep σ R.H) :=
    { action := matrixRep τ
      restricts := fun a => congrArg Matrix.mulVecLin (R.restricts W a)
      bracket := hb }
  have hm (g : R.H) : X.matrixAction g = τ g := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [X.matrixAction_mulVec,← hu Y]
    rfl
  have hg (g : R.H) : InClosure ℚ (range σ) (X.matrixAction g) := by
    rw [hm]
    exact fun _ _ _ h => h _ (R.image_mem E g)
  let J : IntegralRepresentation X.matrixAction :=
    { e := 1
      σ := (W.integerPiMatrices z).comp R.π
      compares g := by
        rw [hm]
        change _ = 1 * (τ g).map (algebraMap ℚ ℂ) * 1
        rw [one_mul,mul_one]
        ext i j
        exact (map_intCast (algebraMap ℚ ℂ) _).symm }
  let L : D.MovingLift E := ⟨R.H,R.contains,R.finite,X,hu,hg,J⟩
  refine ⟨L,rfl,rfl,W.label,R.flags W,?_⟩
  intro g x p
  change ((X.matrixAction g).map (algebraMap ℚ ℂ)).mulVec '' _ = _
  rw [hm]
  let F := R.flags W
  have h := (R.rationalAction W g).2 x
  exact (RationalChange.ofRepresentation τ g).step_image (F.polarized _).basis (F.polarized _).basis h p

end FaithfulSpread.DeckRetraction

theorem ModelObj.exists_cover_horizontal_spread (A B : ModelObj) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)
    (hc : IsCoveringMap hf.onPoints) (z : A.X) (hfin : (f ⁻¹' {f z}).Finite) :
    ∃ (D : FaithfulSpread A z) (R : D.DeckRetraction), ∀ (r : ℕ) (V : Variation A.M r),
      D.FiniteTraceOrbit V ∧ ∀ E : V.MonodromySplit A.smooth z,
        ∃ L : D.MovingLift E, L.H = R.H ∧ L.marking.e = 1 ∧ L.HasFlags := by
  obtain ⟨D,⟨R⟩⟩ := A.exists_cover_retraction B hf hb hc z hfin
  exact ⟨D,R,fun _ V => ⟨R.finite_trace V,R.exists_horizontal⟩⟩

end
end ZilberPink.Coordinates
