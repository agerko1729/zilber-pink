import ZilberPink.BKUAnchorMonodromyRank
import ZilberPink.BKUAnchorRank
import ZilberPink.SpinDimensionIndex
import ZilberPink.GradingLieNormalizer

/-!
# The arithmetic envelope and the monodromy of a smooth piece

The equivariant image of the spread has arithmetic closure containing
the original subvariety. In the marking at any point of the piece,
the generic group of the spread lies in the ambient generic group
and normalizes the monodromy Lie algebra of the piece. Its orbit
dimension bounds that of the arithmetic envelope of the subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} (y : (AnchorSpread.piece B Y).B.X)

local notation "P" => AnchorSpread.piece B Y
local notation "z" => SmoothPiece.val (AnchorSpread.piece B Y) y
local notation "H" => lieSpace (rational_algebraicMonodromy (pullback V (SmoothPiece.regular (AnchorSpread.piece B Y))) y)

/-- A single rational subgroup witnesses the rank bound and both containments. -/
theorem exists_envelope_normalizing_group :
    ∃ (G : Set (Mat r)) (hG : RationalGroup G), G ⊆ V.genericGroup z ∧ G ⊆ normalizer H ∧
      hodgeTorus V.weight V.label (V.H z z) ⊆ G ∧
      V.data.a (hb.envelope Y) ≤ Filtered.rank (parabolicSpace V.label (V.H z z)) (lieSpace hG) := by
  obtain ⟨D, k, hk, he, ha, _⟩ := AnchorSpread.exists_spread hb Y y
  let W := V.pullback hk
  have hz : k (D.incl y) = z := congrFun he y
  let Z := hk.imageClosure (whole D.S.obj.X)
  have hd : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
    hk.imageClosure_defined D.S.stable hb ha D.S.obj.M.definedOverAlgebraics_univ
  have hY : Y ≤ Z := by
    change (Y : Set B.X) ⊆ closure (k '' univ)
    rw [← (P).closure_range, ← he, image_univ]
    exact closure_mono (range_comp_subset_range _ _)
  have hK : (D.incl_regular.loops y).range.Normal := by
    change D.pointed.fiberLoops.range.Normal
    rw [D.exact_loops]
    infer_instance
  let G := W.genericGroup (D.incl y)
  let hG := W.rational_genericGroup D.S.obj.smooth (D.incl y)
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · rw [← hz]
    exact V.pullback_genericGroup_le hk (D.incl y)
  · rw [← V.pullback_comp_eq hk D.incl_regular (P).regular he]
    exact W.genericGroup_normalizes_of_normal_range D.incl_regular y hK
  · rw [← hz]
    exact W.torus_subset_genericGroup (D.incl y)
  have hr := W.domain_eq_generic_rank (D.incl y)
  change W.data.a (whole D.S.obj.X) =
    Filtered.rank (parabolicSpace V.label (V.H (k (D.incl y)) (k (D.incl y)))) (lieSpace hG) at hr
  rw [hz] at hr
  rw [← hr, (V.pullback_ranks hk B.smooth _).2]
  exact V.domain_mono (hb.envelope_le hd hY)

theorem domain_piece_envelope_le_of_normalizes {R : Submodule ℂ (Mat r)}
    (hR : ∀ X ∈ lie (V.genericGroup z), (∀ T ∈ H, X * T - T * X ∈ H) → X ∈ R) :
    V.data.a (hb.envelope Y) ≤ Filtered.rank (parabolicSpace V.label (V.H z z)) R := by
  obtain ⟨G, hG, hg, hn, _, hr⟩ := V.exists_envelope_normalizing_group hb y
  refine hr.trans (Filtered.rank_mono _ ?_)
  intro X hX
  exact hR X (lieSpace_mono hG (V.rational_genericGroup B.smooth z) hg hX)
    (lie_normalizer_iff.mp (lieSpace_mono hG (rational_normalizer (GradingLie.rational_lie _)) hn hX))

theorem domain_envelope_le_of_normalizes {R : Submodule ℂ (Mat r)}
    (hR : ∀ X ∈ lie (V.genericGroup z), (∀ T ∈ H, X * T - T * X ∈ H) → X ∈ R) :
    V.data.a (hb.envelope (ZilberPink.point z)) ≤ Filtered.rank (parabolicSpace V.label (V.H z z)) R := by
  have hy : z ∈ (Y : Set B.X) := by
    rw [← (P).closure_range]
    exact subset_closure (mem_range_self y)
  exact (V.domain_mono (hb.envelope_le (hb.envelope_defined Y)
    (singleton_subset_iff.mpr (hb.le_envelope Y hy)))).trans (V.domain_piece_envelope_le_of_normalizes hb y hR)

theorem domain_envelope_le_normalizer :
    V.data.a (hb.envelope Y) ≤ Filtered.rank (parabolicSpace V.label (V.H z z))
      (lieSpace (V.rational_genericGroup B.smooth z) ⊓
       lieSpace (rational_normalizer (GradingLie.rational_lie ((V.pullback (P).regular).rational_algebraicMonodromy y)))) :=
  V.domain_piece_envelope_le_of_normalizes hb y fun _ hx hn => ⟨hx, lie_normalizer_iff.mpr hn⟩

end
end ZilberPink.Coordinates.Variation
