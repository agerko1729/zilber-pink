import ZilberPink.CMReturnGraph
import ZilberPink.ArithmeticModelBranch
import ZilberPink.BKUAnchorSimpleEnvelope
import ZilberPink.BKUCrossArithmetic
import ZilberPink.BKUTorusReturn
import ZilberPink.BKUImmersedCM
import ZilberPink.CMMatchRank

/-!
# Arithmeticity of CM points at full immersive period charts

For an arbitrary rank and base dimension, the hypotheses at the point
are zero point orbit dimension and equality of three dimensions:
the differential rank, the source dimension and the generic orbit
dimension. Only the base carries an arithmetic structure.

A rational element of the point group fixes the central filtration.
Its local graph is contained in an arithmetic special correspondence
with both projections dominant. The branch through the point contains
the local arithmetic envelope of the diagonal point. Thus the element
fixes the filtration along the envelope downstairs. Positive orbit
dimension there would give a rational element violating this conclusion.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r)
    (hb : B.M.StableOverAlgebraics) {x : B.X}
    (L : B.M.ImmersedPlot (whole B.X) x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : flagRank V.label F = d)
    (ha : V.data.a (whole B.X) = d)

include hb in
private theorem diagonal_specializes {y : B.X} (hy : y ∈ B.M.arithmeticClosure {x}) :
    (⟨y,y⟩ : (B.product B).X) ∈ (B.product B).M.arithmeticClosure {⟨x,x⟩} := by
  let hc : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let Z := hc.envelope (ZilberPink.point ⟨x,x⟩)
  let S := {t : B.X | (⟨t,t⟩ : (B.product B).X) ∈ (Z : Set (B.product B).X)}
  have hS : Chow.DefinedOverAlgebraics B.M.chow S := by
    apply hb.defined_of_mapsTo (Z.isClosed.preimage B.M.regular_diagonal.continuous)
    intro σ u hu
    have h := hc.mapsTo_envelope _ σ hu
    have he : hc.act σ ⟨u,u⟩ = ⟨hb.act σ u,hb.act σ u⟩ := B.M.act_segre B.M hb hb σ _
    change hc.act σ ⟨u,u⟩ ∈ (Z : Set (B.product B).X) at h
    rw [he] at h
    exact h
  exact B.M.arithmeticClosure_minimal hS (singleton_subset_iff.mpr (hc.le_envelope _ rfl)) hy

include hb hF hr ha in
/-- Every rational return fixes the filtration locally along the
arithmetic envelope. The ambient period map need not be proper. -/
theorem fixes_on_envelope_of_full_chart (e : RationalChange r) (he : e.l ∈ V.genericGroup x)
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p) :
    B.M.Near x (fun y => y ∈ B.M.arithmeticClosure {x} →
      ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p) := by
  let C := B.product B
  let hc : C.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let W := V.productSum V rfl
  obtain ⟨g,j,h₀,hg,hj,hi,hm,hdom⟩ := V.exists_return_graph L hF hr ha e he hfix
  have hpatch : g 0 ∈ W.patch ⟨x,x⟩ := by rw [h₀]; exact W.covers _
  obtain ⟨Y,hY,hk,hl⟩ := ReturnLocus.exists_special_of_match V x e hg hpatch hm
  have hq := hdom Y hl
  have hA : Chow.DefinedOverAlgebraics C.M.chow (Y : Set C.X) :=
    V.product_special_defined V rfl hc hq.1 hq.2 ((W.pathSpecial_eq_smooth C.smooth).symm ▸ hY)
  have hiso := V.isolated_flag_of_immersive L.toLocalPlot hF hr
  have hd : sdim Y ≤ (d : ℤ) := (V.product_domain_of_isolated_flag hiso (h₀ ▸ hl.self_of_nhds)).trans
    (hk.trans_eq ha)
  have hw := hc.near_of_branch hg hj hi hA hd hl hm
  rw [h₀] at hw
  exact (B.M.regular_diagonal.preimage_near hw).mono fun y h hy => h (diagonal_specializes hb hy)

include hb hF hr ha in
/-- At a CM point where the period map is locally immersive onto
a full-dimensional domain, the point has algebraic coordinates. -/
theorem algebraic_of_full_chart (hx : V.pointOrbitRank x = 0) : B.M.AlgebraicPoint x := by
  apply (hb.singleton_iff_algebraicPoint x).mp
  apply (hb.envelope_eq_iff (ZilberPink.point x)).mp
  by_contra hn
  let T := envelopeModel hb (ZilberPink.point x)
  obtain ⟨Z,hZ,_,_⟩ := T.exists_envelope_lift
  obtain ⟨u,hu⟩ := Z.isIrreducible.nonempty
  rw [hZ] at hu
  have heq : T.val u = x := hu
  let W := V.pullback T.regular
  have h₀ : W.pointOrbitRank u = 0 := by change V.pointOrbitRank (T.val u) = 0; rw [heq,hx]
  have hs := V.special_point_of_immersive_flag hx L.toLocalPlot hF hr
  have hlt := V.domain_lt_of_special_smooth B.smooth hs (lt_of_le_of_ne (hb.le_envelope _) (Ne.symm hn))
  have ht : T.regular.imageClosure (whole T.obj.X) = hb.envelope (ZilberPink.point x) :=
    T.toSmoothPiece.image_of_whole
  have hp : 0 < W.data.a (whole T.obj.X) := by
    rw [(V.pullback_ranks T.regular B.smooth _).2,ht]
    simpa only [V.domain_point,hx] using hlt
  obtain ⟨e,he,hfix,hm⟩ := W.exists_rational_return T.obj.smooth h₀ hp
  change e.l ∈ V.markedGroup (T.val u) (T.val u) at he
  change ∀ p, step V.label (e.l * V.H (T.val u) (T.val u)) p = step V.label (V.H (T.val u) (T.val u)) p at hfix
  rw [heq] at he hfix
  have hG := pointGroup_le _ _ _ (V.rational_genericGroup B.smooth x) (V.torus_subset_genericGroup x)
  have hh := V.fixes_on_envelope_of_full_chart hb L hF hr ha e (hG he) hfix
  apply hm
  have hu' := T.regular.preimage_near (y:=u) (heq.symm ▸ hh)
  refine hu'.mono fun t h => h ?_
  have hmem : T.val t ∈ (T.regular.imageClosure (whole T.obj.X) : Set B.X) :=
    subset_closure ⟨t,mem_univ _,rfl⟩
  rw [ht] at hmem
  rw [heq]
  exact hmem

end
end ZilberPink.Coordinates.Variation
