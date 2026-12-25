import ZilberPink.ModelConjugation.Criterion
import ZilberPink.MovingPeriods.Density

/-!
# Which optimal points still require a denominator bound

Minimum-rank optimal points are finite on every input satisfying
moving rigidity, whatever the dimension gap. They require no
arithmetic hypotheses. Only points strictly above the stationary
rank and below the source defect remain.
-/

namespace ZilberPink.Coordinates.Variation
open Set HorizontalDimension RationalAdvance RankSections ConjugateCount ModelConjugation
open private singleton_inj from ZilberPink.GlobalCounts.Criterion
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} (h : MovingRigidity (B:=B) V)

include h in
theorem MovingRigidity.minimum_optima (Y : Subvariety B.X) :
    {Z ∈ optima V.data.δ (inside (Y : Set B.X)) |
      V.data.δ Z ≤ V.data.a Y - V.restrictedMonodromyRank Y}.Finite := by
  letI := B.M.noetherian
  refine (h.drops.finite_optima _ Y.isClosed).subset fun Z hz => ⟨hz.1.1,fun W hw hs => ?_⟩
  have ht := hz.1.2 W hw hs
  have hm := V.stationary_rank_antitone (show W ≤ Y from hw)
  have hu := hz.2
  dsimp only at hm ⊢
  omega

private theorem point_period_optimum {Y : Subvariety B.X} {x : B.X} (hx : x ∈ optimalPoints V Y) :
    point x ∈ optima V.data.δ (inside (Y : Set B.X)) := by
  refine ⟨hx.1,fun W hw hs => ?_⟩
  have ht := hx.2 W hw hs
  have hm := V.period_le_sdim W
  rw [V.source_defect_sdim,V.source_defect_sdim,B.point_dim] at ht
  unfold Data.δ
  rw [V.period_point x]
  omega

include h in
theorem MovingRigidity.minimum_points (Y : Subvariety B.X) :
    {x ∈ optimalPoints V Y | V.pointOrbitRank x ≤ V.data.a Y - V.restrictedMonodromyRank Y}.Finite := by
  refine ((h.minimum_optima Y).preimage singleton_inj.injOn).subset fun x hx => ⟨point_period_optimum hx.1,?_⟩
  simpa only [Data.δ,V.domain_point,V.period_point,sub_zero] using hx.2

/-- A bound only in the open interval between the stationary rank
and the source defect. The field degree is the joint chart degree. -/
def InteriorEstimate (V : Variation B.M r) (Y : Subvariety B.X) : Prop :=
  ∀ S : Finset ℂ, ∃ A k : ℕ, ∀ x ∈ optimalPoints V Y,
    V.data.a Y - V.restrictedMonodromyRank Y < V.pointOrbitRank x → V.pointOrbitRank x < V.data.e Y →
    ∀ j, B.M.rep x j ≠ 0 → let d := relDegree S (B.M.chart j x)
      0 < d → lieDenominator V (point x) ≤ A * (1 + d)^k

include h in
theorem MovingRigidity.degree_iff {Y : Subvariety B.X} (hd : 0 < sdim Y) :
    DegreeEstimate V Y ↔ V.InteriorEstimate Y := by
  constructor
  · intro he S
    obtain ⟨A,k,hA⟩ := he S
    exact ⟨A,k,fun x hx _ _ => hA x hx⟩
  intro he S
  obtain ⟨N,hN⟩ := ((h.minimum_points Y).image fun x => lieDenominator V (point x)).bddAbove
  obtain ⟨A,k,hA⟩ := he S
  refine ⟨max A N,k,fun x hx j hj hd' => ?_⟩
  by_cases ht : V.data.a Y - V.restrictedMonodromyRank Y < V.pointOrbitRank x
  · have hn : point x ≠ Y := ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne
    have hs := hx.2 Y Subset.rfl (lt_of_le_of_ne hx.1 hn)
    rw [V.source_defect_point] at hs
    exact (hA x hx ht hs j hj hd').trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  exact ((hN ⟨x,⟨hx,le_of_not_gt ht⟩,rfl⟩).trans (le_max_right A N)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

include h in
theorem MovingRigidity.criterion (hi : DomainInvariant (B:=B) V) :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, 0 < sdim Y → V.data.p Y = sdim Y →
      sdim Y + 2 ≤ V.restrictedMonodromyRank Y → V.InteriorEstimate Y := by
  rw [finiteOptima_iff_conjugate_degree]
  refine ⟨fun ht Y hd hp _ => (h.degree_iff hd).mp (ht Y hd hp).2,fun ht Y hd hp => ?_⟩
  refine ⟨hi.drop hd,(h.degree_iff hd).mpr ?_⟩
  by_cases he : sdim Y + 2 ≤ V.restrictedMonodromyRank Y
  · exact ht Y hd hp he
  refine fun _ => ⟨0,0,fun x _ ha hb => ?_⟩
  rw [V.source_defect_sdim] at hb
  omega

end
end ZilberPink.Coordinates.Variation
