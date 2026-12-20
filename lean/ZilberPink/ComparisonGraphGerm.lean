import ZilberPink.ComparisonGraphBaire
import ZilberPink.ComparisonGraphLocal
import ZilberPink.ComparisonTransportHeight

/-!
# From pointwise Hodge representations to local homomorphisms

Nonmeagreness suffices, even for variations of different
weights and with the representation varying from point to point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {S : ModelObj} {r s : ℕ} {V : Variation S.M r} {W : Variation S.M s} {i x : S.X}
    {φ : Mat r → Mat s}

private theorem op_of_graph (h : V.ChartRepresentation W i i φ x)
    {y : S.X} (hy : S.M.point y ∈ V.graphPoints W i (RegularHom.blockGraph (V.markedGroup i x) φ))
    {b : ℂ} (hb : b ≠ 0) :
    φ (torusOperator V.weight V.label (V.H i y) b) = torusOperator W.weight W.label (W.H i y) b := by
  obtain ⟨_,ψ,⟨hi,_,hψ,he⟩,hg⟩ := hy
  have ht := torus_le_pointGroup _ _ _ (torusOperator_mem V.weight V.label _ (V.polarized i y hi).basis hb)
  have hu := hψ.mem_blockGraph (V.markedGroup_rational hi) ht
  simp only [ProjectiveModel.value_point] at he
  rw [he b hb,hg] at hu
  exact h.2.2.1.of_mem_blockGraph (V.markedGroup_rational h.1) ((V.markedGroup_rational hi).det_ne ht) hu

private theorem op_of_closure_graph (h : V.ChartRepresentation W i i φ x)
    {y : S.X} (hi : y ∈ V.patch i) (hj : y ∈ W.patch i)
    (hy : S.M.point y ∈ closure (V.graphPoints W i (RegularHom.blockGraph (V.markedGroup i x) φ)))
    (b : ℂ) (hb : b ≠ 0) :
    φ (torusOperator V.weight V.label (V.H i y) b) = torusOperator W.weight W.label (W.H i y) b := by
  have ht := torus_le_pointGroup _ _ _ (torusOperator_mem V.weight V.label _ (V.polarized i y hi).basis hb)
  have hc : ContinuousAt (fun p => torusOperator V.weight V.label (V.H i (S.M.value p)) b) (S.M.point y) :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => V.continuousAt_torusOperator S.smooth hi b j k
  have hd : ContinuousAt (fun p => torusOperator W.weight W.label (W.H i (S.M.value p)) b) (S.M.point y) :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => W.continuousAt_torusOperator S.smooth hj b j k
  have hh := (h.2.2.1.analyticAt ((V.markedGroup_rational hi).det_ne ht)).continuousAt.comp_of_eq hc rfl
  have he := tendsto_nhds_unique_of_frequently_eq hh.tendsto hd.tendsto
    ((mem_closure_iff_frequently.mp hy).mono fun v hv => op_of_graph h (y:=S.M.value v) hv hb)
  exact he

theorem LocalHodgeRepresentation.of_nonmeagre (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x})) :
    V.LocalHodgeRepresentation W := by
  obtain ⟨i,G,_,hn⟩ := exists_nonmeagre_graph h
  let E := V.graphPoints W i G
  have hu : (interior (closure E)).Nonempty := by
    by_contra hc
    exact hn (IsNowhereDense.isMeagre (not_nonempty_iff_eq_empty.mp hc))
  obtain ⟨a,ha⟩ := hu
  obtain ⟨u,⟨hm,φ,hφ,hG⟩,hu⟩ := ((mem_closure_iff_frequently.mp (interior_subset ha)).and_eventually
    (isOpen_interior.mem_nhds ha)).exists
  let x := S.M.value u
  have hn' : S.M.Near x (fun y => S.M.point y ∈ closure E) :=
    (S.M.eventually_point_iff x _).mp (mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨A⟩ := S.smooth.2.exists_local_plot x
  have hg : S.M.Near x (fun y => y ∈ V.patch i ∧ V.markedGroup i y ⊆ V.markedGroup i x) :=
    ProjectiveModel.Near.mono (V.groupGerm_of_max (Y:=whole S.X) A hφ.1 hm) fun _ he => he (mem_univ _)
  refine of_generic_germ S.smooth hm (φ:=φ) (i:=i) (j:=i) ?_
  refine ((hg.and (W.openPatch _ _ hφ.2.1)).and hn').mono fun y ⟨⟨⟨hi,he⟩,hj⟩,hy⟩ => ?_
  refine ⟨hi,hj,hφ.2.2.1.restrict he,op_of_closure_graph hφ hi hj ?_⟩
  rwa [hG]

theorem localHodgeRepresentation_iff_nonmeagre :
    V.LocalHodgeRepresentation W ↔ ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}) := by
  refine ⟨fun h => ?_,LocalHodgeRepresentation.of_nonmeagre⟩
  letI := S.M.locallyCompactSpace_points
  letI : Nonempty S.M.Points := Nonempty.map S.M.point inferInstance
  rw [eq_univ_of_forall (show ∀ x, x ∈ {x | V.RepresentsAt W x} from h.representsAt),preimage_univ]
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.ModelObj

theorem HeightPowers.of_nonmeagre {S : ModelObj} {w v : ℤ} {U : WeightedVariation S.M w} {W : WeightedVariation S.M v}
    (h : S.HeightPowers U) (hS : S.M.StableOverAlgebraics) (hq : ¬ IsMeagre (S.M.value ⁻¹' {x | U.V.RepresentsAt W.V x})) :
    S.HeightPowers W := h.representation hS (.of_nonmeagre hq)

end ZilberPink.Coordinates.ModelObj
