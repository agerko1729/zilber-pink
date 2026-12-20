import ZilberPink.ComparisonGraphGroup
import ZilberPink.ComparisonAdjointPointwise
import ZilberPink.BaireRetraction

/-!
# Selecting one rational graph on a common marking

The matrices and defining functions may depend on the
point. The rational groups defined by the closed graphs
in a fixed marking belong to a countable family.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Topology
noncomputable section

variable {S : ModelObj} {r s t : ℕ} {V : Variation S.M r} {W : Variation S.M s} {U : Variation S.M t}
    {i j k x : S.X}

private theorem compose_at {φ : Mat r → Mat s} {ψ : Mat s → Mat t} (h : V.ChartRepresentation W i j φ x)
    (g : W.ChartRepresentation U j k ψ x) : ∃ F, V.ChartRepresentation U i k F x := by
  obtain ⟨hi,hj,hf,he⟩ := h
  obtain ⟨_,hl,hg,he'⟩ := g
  obtain ⟨F,hF⟩ := RegularHom.exists_composite hf.regular hg.regular
  have hB := (V.polarized i x hi).basis
  have hm := hf.maps_pointGroup hB (W.polarized j x hj).basis he
  obtain ⟨hr,ht⟩ := hF (V.markedGroup_rational hi) hf hg hm
  refine ⟨F,hi,hl,hr,fun z hz => ?_⟩
  rw [ht (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB hz)),Function.comp_apply,he z hz,he' z hz]

theorem RepresentsAt.in_charts (h : V.RepresentsAt W x) (hi : x ∈ V.patch i) (hj : x ∈ W.patch j) :
    ∃ φ, V.ChartRepresentation W i j φ x := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := compose_at (V.near_chartRepresentation_transition (V.covers x) hi).self hφ
  exact compose_at hψ (W.near_chartRepresentation_transition hj (W.covers x)).self

def graphPoints (V : Variation S.M r) (W : Variation S.M s) (i : S.X) (G : Set (Mat (r+s))) : Set S.M.Points :=
  S.M.value ⁻¹' {x | V.dimPointLie x = V.data.g (whole S.X) ∧
    ∃ φ, V.ChartRepresentation W i i φ x ∧ RegularHom.blockGraph (V.markedGroup i x) φ = G}

theorem exists_nonmeagre_graph (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x})) :
    ∃ (i : S.X) (G : Set (Mat (r+s))), RationalGroup G ∧ ¬ IsMeagre (V.graphPoints W i G) := by
  let E := S.M.value ⁻¹' {x | V.RepresentsAt W x ∧ V.dimPointLie x = V.data.g (whole S.X)}
  have hE : ¬ IsMeagre E := by
    intro he
    apply h
    refine (he.union V.meagre_nonmaximal).mono fun x hx => ?_
    by_cases ht : V.dimPointLie (S.M.value x) = V.data.g (whole S.X)
    · exact Or.inl ⟨hx,ht⟩
    exact Or.inr ht
  let A (x : S.M.Points) := S.M.value ⁻¹' (V.patch (S.M.value x) ∩ W.patch (S.M.value x))
  have ha (x : S.M.Points) : A x ∈ 𝓝 x :=
    (S.M.eventually_point_iff (S.M.value x) _).mpr
      ((V.openPatch _ _ (V.covers _)).and (W.openPatch _ _ (W.covers _)))
  obtain ⟨T,hT,ht⟩ := (HereditarilyLindelofSpace.isLindelof E).elim_nhds_subcover'
    (fun x _ => A x) (fun x _ => ha x)
  have hb : E ⊆ ⋃ x ∈ T, E ∩ A x.val := by
    intro y hy
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨x,hx,hy,hy'⟩
  obtain ⟨x,_,hx⟩ := exists_of_not_isMeagre_biUnion hT (fun hm => hE (hm.mono hb))
  let i := S.M.value x.val
  have he : E ∩ A x.val ⊆ ⋃ G ∈ {G | RationalGroup G}, V.graphPoints W i G := by
    rintro y ⟨⟨hr,hg⟩,hy,hy'⟩
    obtain ⟨φ,hφ⟩ := hr.in_charts hy hy'
    exact mem_iUnion₂.mpr ⟨_,hφ.2.2.1.rational_blockGraph (V.markedGroup_rational hy),hg,φ,hφ,rfl⟩
  obtain ⟨G,hG,hn⟩ := exists_of_not_isMeagre_biUnion (countable_rationalGroups (r+s)) (fun hm => hx (hm.mono he))
  exact ⟨i,G,hG,hn⟩

end
end ZilberPink.Coordinates.Variation
