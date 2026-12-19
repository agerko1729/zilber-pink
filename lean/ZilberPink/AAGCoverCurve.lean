import ZilberPink.AAGCurveEquations
import ZilberPink.AAGCurveProjection
import ZilberPink.AACSmooth
import ZilberPink.ProjectivePaths
import ZilberPink.DominatingPlots

/-!
# A smooth irreducible curve surjective on the fundamental group

Connectedness of the restricted covering follows by lifting paths
deformed into the affine line. Smoothness follows from the local
analytic branches and the polynomial parameter.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter Function PrimeChart PathCover
open scoped Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection d) (L : AffineSlice F.p)

theorem slice_local_form (y : F.slice L) :
    ∃ b : ℂ → Vec n, AnalyticAt ℂ b (AffineLine.coord (F.curveMap L y)) ∧
      (F.model L).Near y (fun x => (F.model L).chart F.j x = b (AffineLine.coord (F.curveMap L x))) := by
  let N := F.model L
  let u := N.point y
  obtain ⟨b,hb,hh⟩ := F.local_form (F.into L u)
  have he (v : N.Points) : (F.proj (F.into L v)).val = L.vector (AffineLine.coord (F.curveMap L (N.value v))) :=
    F.on_line L v
  refine ⟨b ∘ L.vector,hb.comp_of_eq (L.analytic_vector _) (he u).symm,?_⟩
  apply (N.eventually_point_iff y (fun v => N.chart F.j (N.value v) =
    b (L.vector (AffineLine.coord (F.curveMap L (N.value v)))))).mp
  exact (((F.into L).continuous.tendsto u).eventually hh).mono fun v h => h.trans (congrArg b (he v))

def curve : (F.model L).CurveProjection L.P where
  f := F.curveMap L
  regular := F.regular_curveMap L
  cover := (F.down_cover L).homeomorph_comp (AffineLine.classicalLine L.P)
  onto := (AffineLine.classicalLine L.P).surjective.comp (F.down_onto L)
  finite z := by
    apply (F.down_finite L ((AffineLine.classicalLine L.P).symm z)).subset
    intro v hv
    exact (AffineLine.classicalLine L.P).eq_symm_apply.mpr hv
  j := F.j
  coord_ne y := F.coord_ne _ y.property.1
  local_form := F.slice_local_form L
  param := F.parameter L
  parameter := F.parameter_eq L
  relations := F.relations ∪ range (F.constraint L)
  image := F.image_chart L
  monic := F.monic_slice L

variable [IrreducibleSpace X]

theorem connected_region : PathConnectedSpace F.region := by
  have h : ¬ ((whole X) : Set X) ⊆ F.Uᶜ := by
    obtain ⟨x,hx⟩ := F.nonempty
    exact fun h => h (mem_univ x) hx
  have ha := M.isPathConnected_diff F.openU.isClosed_compl h
  change IsPathConnected (M.value ⁻¹' (univ \ F.Uᶜ)) at ha
  rw [diff_compl,univ_inter] at ha
  exact isPathConnected_iff_pathConnectedSpace.mp ha

theorem connected_slice : PathConnectedSpace (F.model L).Points := by
  haveI := F.connected_region
  haveI := pathConnected_punctured L.P
  obtain ⟨y,hy⟩ := F.down_onto L L.w
  have h : Surjective (FundamentalGroup.map L.inc (F.down L y)) := hy.symm ▸ L.loops
  exact pathConnected_restriction F.cover (F.down_cover L) (F.square L) (F.embedding L).injective h

theorem irreducible_slice : IrreducibleSpace (F.slice L) := by
  haveI := F.connected_slice L
  let N := F.model L
  have hc := N.preconnectedSpace_points_iff.mp inferInstance
  obtain ⟨y,_⟩ := F.down_onto L L.w
  exact (irreducibleSpace_def _).mpr ⟨⟨N.value y,mem_univ _⟩,((F.curve L).smooth.analyticCover hc).isPreirreducible⟩

theorem loops_slice (hs : M.Smooth) :
    ∃ y : (F.model L).Points, Surjective (FundamentalGroup.map (F.coordinates L).regular.onPoints y) := by
  obtain ⟨y,hy⟩ := F.down_onto L L.w
  have h : Surjective (FundamentalGroup.map L.inc (F.down L y)) := hy.symm ▸ L.loops
  have hl := surjective_restriction F.cover (F.down_cover L) (F.square L) (F.embedding L).injective h
  exact ⟨y,surjective_comp (M.open_fundamental_surjective F.openU hs (F.into L y)) hl⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
