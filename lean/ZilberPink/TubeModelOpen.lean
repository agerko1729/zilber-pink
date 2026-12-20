import ZilberPink.TubeModelPair
import ZilberPink.RelativeLineTube

/-!
# A smooth arithmetic model for the complement of finitely many section graphs
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open RelativeLine Energy.Characters

namespace TubeModel

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q : ℕ} (v : Fin q → Site ht)

def region : Set (T.product line).X :=
  {t | ∀ i, (v i).f t.fst ≠ t.snd}

theorem region_open : IsOpen (region v) := by
  have he : region v = ⋂ i, {t | (v i).f t.fst ≠ t.snd} := by ext; simp [region]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (((v i).regular.comp (T.M.regular_fst line.M)).isClosed_equalizer (T.M.regular_snd line.M)).isOpen_compl

theorem region_nonempty : (region v).Nonempty := by
  let u := Classical.arbitrary T.X
  let P := Finset.univ.image (fun i => AffineLine.coord ((v i).f u))
  let z := Classical.arbitrary (AffineLine.Space P)
  let w : line.X := AffineLine.of (AffineLine.coord z) (by simp)
  refine ⟨⟨u,w⟩,fun i he => AffineLine.coord_notMem z ?_⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg AffineLine.coord he⟩

def obj : ModelObj := by
  let D := T.product line
  have he : region v ∩ (whole D.X : Set D.X) = region v := inter_univ _
  haveI := Subtype.irreducibleSpace (show IsIrreducible (region v) from
    he ▸ SmoothPiece.irreducible_open (region_open v) (he.symm ▸ region_nonempty v))
  exact ⟨_,D.n,D.M.restrictOpen (region_open v),D.M.smooth_restrictOpen (region_open v) D.smooth⟩

theorem stable : (obj v).M.StableOverAlgebraics := by
  intro σ x
  let h := T.M.stableOverAlgebraics_segre line.M ht AffineLine.stable
  obtain ⟨c,hc,he⟩ := h.act_spec σ x.val
  refine ⟨⟨h.act σ x.val,?_⟩,c,hc,he⟩
  intro i hi
  have hh := T.M.act_segre line.M ht AffineLine.stable σ x.val
  rw [hh] at hi
  change (v i).f (ht.act σ x.val.fst) = AffineLine.stable.act σ x.val.snd at hi
  rw [(v i).equivariant] at hi
  exact x.property i ((AffineLine.stable.act σ).injective hi)

theorem regular_inclusion : (obj v).M.RegularInCharts (T.product line).M Subtype.val :=
  ((T.product line).M.sameCoordinates_restrictOpen (region_open v)).regular

theorem regular_base : (obj v).M.RegularInCharts T.M (fun t => t.val.fst) :=
  (T.M.regular_fst line.M).comp (regular_inclusion v)

theorem regular_coordinate : (obj v).M.RegularInCharts line.M (fun t => t.val.snd) :=
  (T.M.regular_snd line.M).comp (regular_inclusion v)

end TubeModel
end
end ZilberPink.Coordinates
