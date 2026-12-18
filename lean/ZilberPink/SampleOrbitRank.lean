import ZilberPink.SampleTransport
import ZilberPink.PeriodDomain
import ZilberPink.VariationGauge
import ZilberPink.GenericHodgeVectors

/-!
# The orbit rank of the generic group at a transported sample

A lowering gauge identifies nearby flags whose tori belong
to a fixed group. On a sheet of the subvariety the fixed
group is attained arbitrarily close to the sample.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {r : ℕ} {G H : Set (Mat r)}

/-- Conjugate the acting group and move the flag by the same
change of basis. The flag need not define the acting group. -/
theorem RationalChange.rank_of_group_image (e : RationalChange r)
    (hG : RationalGroup G) (hH : RationalGroup H) (he : e.act '' G = H)
    (a : Fin r → ℤ) (B : Mat r) :
    Filtered.rank (parabolicSpace a (e.l * B)) (lieSpace hH) =
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  have h₁ := e.maps_lie (image_subset_iff.mp he.le)
  have h₂ : MapsTo e.reverse.act (lie H) (lie G) := by
    apply e.reverse.maps_lie
    rw [← he]
    rintro _ ⟨T, hT, rfl⟩
    rwa [e.reverse_act]
  have hf (p) : e.l.mulVec '' step a B p = step a (e.l * B) p := (columnSpace_mul _ _ _).symm
  rw [← orbitRank_eq_filtered, ← orbitRank_eq_filtered]
  apply congrArg (fun p => (maxRank r p : ℤ))
  funext k
  exact propext ⟨e.reverse.independentMod_map h₂ (e.maps_parabolic hf),
    e.independentMod_map h₁ (e.reverse.maps_parabolic (fun p => e.reverse_image (hf p)))⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X} {x y i : X}

/-- On the locus of flags whose marked Hodge tori lie in a
fixed rational group, its orbit dimension is locally constant. -/
theorem near_group_orbitRank (hs : M.Smooth) (hi : x ∈ V.patch i)
    (hG : RationalGroup G) (hx : V.markedGroup i x ⊆ G) :
    M.Near x (fun z => V.markedGroup i z ⊆ G →
      Filtered.rank (parabolicSpace V.label (V.H i z)) (lieSpace hG) =
        Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace hG)) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hp : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  have hpatch := P.plot.eventually_of_near (V.openPatch _ _ hp)
  obtain ⟨_, hL, ht, _⟩ := V.exists_group_on_plot (whole X) P.plot (hpatch.and P.lands)
  obtain ⟨R, _, _, he⟩ := V.exists_plot_gauge P.plot hp hL ht
  rw [P.center] at he
  have hB := V.polarized i x hi
  have hT := (torus_le_pointGroup V.weight V.label (V.H i x)).trans hx
  apply P.near_of_eventually
  filter_upwards [he, hpatch] with t he hi' hsub
  obtain ⟨hd, hl, _, hh⟩ := he
  have hr := hG.lower_gauge_mem_of_torus hB hT hd hl (V.polarized i _ hi')
    ((torus_le_pointGroup _ _ _).trans hsub) (fun p => (hh p).symm)
  obtain ⟨A, ha, hf⟩ := (hG.lower_gauge_mem_iff_orbit hB hT hd hl).mp hr
  rw [parabolicSpace_eq_of_step_eq (fun p => (hh p).trans (hf p)), hG.rank_mul _ hB.basis ha]

variable {V} {γ : Path (M.point x) (M.point y)}

/-- The rank concerns the target group acting at the transported
sample flag. The sample's own orbit may have smaller rank. -/
theorem SamplePath.group_rank (h : V.SamplePath Z γ) (hs : M.Smooth) :
    pointGroup V.weight V.label (V.transportedFrame γ).val ⊆ V.markedGroup y y ∧
    Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val) (V.pointLieSpace y) =
      V.data.a Z := by
  let e := V.transportChange γ
  let G := e.act ⁻¹' V.markedGroup y y
  have hH := V.markedGroup_rational (V.covers y)
  have hG : RationalGroup G := e.rational_preimage hH
  have hx := V.markedGroup_subset_of_mem_closure_orbitSheet hs hG (V.covers x) h.sheet
  constructor
  · rw [V.pointGroup_transportedFrame]
    exact image_subset_iff.mpr hx
  let P := fun z => V.markedGroup x z ⊆ G →
    Filtered.rank (parabolicSpace V.label (V.H x z)) (lieSpace hG) =
      Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace hG)
  have hn : M.Near x P := V.near_group_orbitRank hs (V.covers x) hG hx
  have ht := (M.eventually_point_iff x (fun u => M.Near (M.value u) P)).mpr hn.near
  obtain ⟨u, hu, hpu⟩ := ((mem_closure_iff_frequently.mp h.sheet).and_eventually ht).exists
  obtain ⟨z, hz, ⟨hpz, hm⟩, hg, ha⟩ := V.exists_maxima_near hs hu.1 (hpu.and hu.2.2)
  obtain ⟨hi, hsub⟩ := hm hz
  have him := (V.image_eq_iff_label_eq hi (V.covers y) hg h.maximal e
    (image_subset_iff.mpr hsub)).mpr rfl
  have heq : V.markedGroup x z = G := by
    unfold G
    rw [← him, preimage_image_eq _ (Function.LeftInverse.injective e.reverse_act)]
  have hr : lieSpace hG = V.chartLieSpace hi := by
    apply SetLike.coe_injective
    exact congrArg lie heq.symm
  have he : e.act '' G = V.markedGroup y y := image_preimage_eq _ (Function.RightInverse.surjective e.act_reverse)
  change Filtered.rank (parabolicSpace V.label (e.l * V.H x x)) (lieSpace hH) = _
  rw [e.rank_of_group_image hG hH he, ← hpz hsub, hr, ← V.chart_orbitRank hi, ha]

/-- Transport both flags onward to any common reference marking. -/
theorem SamplePath.group_rank_trans (h : V.SamplePath Z γ) (hs : M.Smooth)
    {z : X} (η : Path (M.point y) (M.point z)) :
    pointGroup V.weight V.label (V.transportedFrame (γ.trans η)).val ⊆
      pointGroup V.weight V.label (V.transportedFrame η).val ∧
    Filtered.rank (parabolicSpace V.label (V.transportedFrame (γ.trans η)).val)
      (lieSpace (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame η).basis)) =
        V.data.a Z := by
  obtain ⟨hg, hr⟩ := h.group_rank hs
  let e := V.transportChange η
  have he : (V.transportedFrame (γ.trans η)).val = e.l * (V.transportedFrame γ).val := by
    change (V.transportChange (γ.trans η)).l * _ = _
    rw [V.transportChange_trans]
    exact mul_assoc _ _ _
  rw [he]
  have heq := (V.pointGroup_transportedFrame η).symm
  constructor
  · have hu : e.act '' pointGroup V.weight V.label (V.transportedFrame γ).val =
        pointGroup V.weight V.label (e.l * (V.transportedFrame γ).val) :=
      e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
    rw [← hu, ← heq]
    exact image_mono hg
  · exact (e.rank_of_group_image (V.markedGroup_rational (V.covers y)) _ heq _ _).trans hr

end Variation
end ZilberPink.Coordinates
