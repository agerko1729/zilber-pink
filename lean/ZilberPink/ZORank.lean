import ZilberPink.OrdinaryComparison

/-!
# Descent by the rank of the relative marking

For the defect inequality it suffices to bound a number at
the original center. It is unnecessary to lift a particular
Lie algebra if this rank bound is known by other means.
-/

namespace ZilberPink.Coordinates.Variation.MarkedGraph

open Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {Z Y : Subvariety X}
    (q : V.MarkedGraph Y)

noncomputable def markingRank : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H q.i (q.base 0))) (tangentMap q.Ψ).range

theorem markingRank_bound (hd : q.Directions (Order.height Z).toNat) (hf : q.FlagBound Z) :
    q.markingRank + sdim Z ≤ sdim Y + V.data.a Z := by
  let F := parabolicSpace V.label (V.H q.i (q.base 0))
  let D := frameDerivative q.S
  let p := (fderiv ℂ q.p 0).toLinearMap
  let f := tangentMap q.Ψ
  let W := (p.prod f).range
  let E := frameDerivative q.flagFrame
  have he : E = D.comp p - f := frameDerivative_moving_comp q.frame.analytic
    q.frame.flags.self_of_nhds.1 q.marking q.identity q.holomorphic q.center
  have hm : W.map (GraphTangent.project F D) ≤ p.range.prod (E.range.map F.mkQ) := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    change (p v,F.mkQ (D (p v) - f v)) ∈ p.range.prod (E.range.map F.mkQ)
    have hv : D (p v) - f v = E v := by rw [he]; rfl
    rw [hv]
    exact ⟨⟨v,rfl⟩,E v,⟨v,rfl⟩,rfl⟩
  have hh := GraphTangent.upper_bound F D W E.range p.range hm
  have hdim : (finrank ℂ p.range : ℤ) ≤ sdim Y := M.projection_rank_le (M.height_lt_top (whole X))
    q.holomorphic q.center q.chart q.analytic q.immersed q.lands
  have hdir : ∃ c : Fin (Order.height Z).toNat → Vec q.s, LinearIndependent ℂ c ∧
      ∀ i, ∃ T ∈ F, (c i,T) ∈ W := by
    obtain ⟨c,hc,hc'⟩ := hd
    exact ⟨fun i => p (c i),hc,fun i => ⟨f (c i),hc' i,c i,rfl⟩⟩
  have hlift : ∀ T ∈ f.range, ∃ v U, (v,U) ∈ W ∧ T - U ∈ F := by
    rintro _ ⟨v,rfl⟩
    exact ⟨p v,f v,⟨v,rfl⟩,by rw [sub_self]; exact F.zero_mem⟩
  exact (GraphTangent.lower_bound F D W f.range hlift hdir).trans (hh.trans (add_le_add hdim hf))

theorem rankEstimate_of_markingRank (hd : q.Directions (Order.height Z).toNat)
    (hf : q.FlagBound Z) (hr : V.data.a Y ≤ q.markingRank) :
    RankEstimate V.data.a sdim Z Y :=
  (add_le_add_left hr _).trans (q.markingRank_bound hd hf)

end ZilberPink.Coordinates.Variation.MarkedGraph
