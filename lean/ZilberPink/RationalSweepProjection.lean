import ZilberPink.RationalSweepPiece
import ZilberPink.RationalSweepAction
import ZilberPink.RationalSweepEmbedded

/-!
# From the embedded test to all arithmetic inputs

Take a smooth stable dense open of the input and a finite
projection defined over the algebraic numbers. Restrict over a
smaller rational principal open where Legendre markers give a
closed period embedding.
-/

namespace ZilberPink.Coordinates.RationalSweep

open Set AffinePrincipal AffinePrincipal.Markers
noncomputable section
variable {k r : ℕ} {A : ModelObj}

theorem EmbeddedThrough.bound (h : EmbeddedThrough k) (ha : A.M.StableOverAlgebraics)
    (V : Variation A.M r) (Y : Subvariety A.X) (hY : Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X)) :
    Bound V Y k := by
  rw [← (ha.envelope_eq_iff Y).mpr hY]
  let T := envelopeModel ha Y
  obtain ⟨d,F,hF⟩ := T.stable.exists_coverProjection
  obtain ⟨p,hp,hd⟩ := rational_multiple F.p F.ne_zero hF.1
  have hc : PrimeChart.ArithmeticProjection.Algebraic (cut (rationalMap d p)) :=
    (map_cut p) ▸ rationalMap_algebraic (rationalCut p)
  let G := F.refineTo (cut_ne _ (rationalMap_ne hp)) (hd.trans (dvd_cut _))
  have hG : G.Arithmetic T.stable := F.arithmetic_refineTo _ _ hF hc
  let P := T.toSmoothPiece.refineOpen G.sourcePiece
  refine of_piece P V hG.source_stable ha ?_ ?_
  · intro σ x
    change T.val (hG.source_stable.act σ x).val = ha.act σ (T.val x.val)
    rw [hG.source_act,T.act_val]
  let U : Variation G.sourceModel.M r := V.pullback P.regular
  obtain ⟨y⟩ := (inferInstance : Nonempty G.targetModel.X)
  obtain ⟨t,⟨C⟩⟩ := G.project_regular.exists_directImageCharts G.project_cover
    (G.targetModel.M.point y) (G.project_finite y)
  have hB : G.targetModel.M.StableOverAlgebraics := stable _ hc _
  have hh : Bound (C.push U) (whole G.targetModel.X) k := h.onCut p hp (C.push U)
  have ht := hh.pullback G.project_regular G.project_surjective G.project_finite hG.source_stable hB (hG.project_act hB)
  exact ht.representation (C.quotient U).representation

theorem embeddedThrough_iff : EmbeddedThrough k ↔ CMSweep.Through k :=
  ⟨fun h _ q hq W Y hy => h.bound (CMSweep.stable_open q hq) W.V Y hy,embedded_of_through⟩

end
end ZilberPink.Coordinates.RationalSweep
