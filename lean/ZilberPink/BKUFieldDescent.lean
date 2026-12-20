import ZilberPink.BKUFieldSpecials
import ZilberPink.BKUFieldRank
import ZilberPink.BKUJetConverse

/-!
# When finite jets decide arithmeticity of all special subvarieties
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics)

/-- With charts supplied, the finite-order negative-slot test is
necessary as well as sufficient. -/
theorem arithmeticSpecials_iff_short (h : V.HasArithmeticCharts univ) :
    V.ArithmeticSpecials (B:=B) ↔
      ∀ x s (L : B.M.ImmersedPlot (whole B.X) x s) (D : V.ArithmeticPatch L)
        (P : ProjectiveModel.FieldProjection hb L), D.projectorPatch.ShortSlots P (V.gradingVector x) := by
  rw [arithmeticSpecials_iff_point_envelope hb]
  constructor
  · exact fun ht x _ _ D P => (D.short_projector_iff P).mpr (ht x)
  intro ht x
  obtain ⟨s,L,⟨D⟩⟩ := h x (mem_univ x)
  obtain ⟨P⟩ := hb.exists_fieldProjection L
  exact (D.short_projector_iff P).mp (ht x s L D P)

variable {A : ModelObj} (ha : A.M.StableOverAlgebraics) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x))

include he in
/-- No surjectivity or finiteness is needed for the comparison at
the image of one point. -/
theorem point_envelope_pullback (y : A.X) :
    (V.pullback hf).data.a (ha.envelope (ZilberPink.point y)) =
      V.data.a (hb.envelope (ZilberPink.point (f y))) := by
  have hy : hf.imageClosure (ZilberPink.point y) = ZilberPink.point (f y) := by
    apply SetLike.coe_injective
    change closure (f '' {y}) = {f y}
    simp
  rw [(V.pullback_ranks hf B.smooth _).2,hf.imageClosure_envelope ha hb he,hy]

include he in
theorem arithmeticSpecials_iff_surjective (ho : Surjective f) :
    (V.pullback hf).ArithmeticSpecials (B:=A) ↔ V.ArithmeticSpecials (B:=B) := by
  refine ⟨?_,fun hs => hs.pullback hf ha hb he⟩
  rw [arithmeticSpecials_iff_point_envelope ha,arithmeticSpecials_iff_point_envelope hb]
  intro h x
  obtain ⟨y,rfl⟩ := ho x
  exact (h y).trans (V.point_envelope_pullback hb ha hf he y)

include he in
theorem rank_eq_of_represented {s : ℕ} (W : Variation A.M s) (y : A.X)
    (h : W.LocalHodgeRepresentation (V.pullback hf))
    (hu : W.pointOrbitRank y = W.data.a (ha.envelope (ZilberPink.point y))) :
    V.pointOrbitRank (f y) = V.data.a (hb.envelope (ZilberPink.point (f y))) := by
  have hm := h.max_of_max A.smooth (ha.le_envelope (ZilberPink.point y) (mem_singleton y)) hu
  exact hm.trans (V.point_envelope_pullback hb ha hf he y)

end Variation

end
end ZilberPink.Coordinates
