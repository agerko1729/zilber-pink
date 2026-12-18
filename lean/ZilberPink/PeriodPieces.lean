import ZilberPink.CountableModelCharts
import ZilberPink.GenericImmersion
import ZilberPink.LocalPeriodBound
import ZilberPink.ProjectiveTopology

namespace ZilberPink.Coordinates.Variation

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- A holomorphic parametrization in one marking, with a frame
that is horizontal at every parameter in the open domain. -/
structure PeriodPiece (Z : Subvariety X) where
  d : ℕ
  U : Set (Vec d)
  g : Vec d → X
  i : X
  B : Vec d → Mat r
  isOpen : IsOpen U
  lands : ∀ t ∈ U, g t ∈ (Z : Set X)
  marked : ∀ t ∈ U, g t ∈ V.patch i
  plot : ∀ t ∈ U, M.Plot (fun s => g (t + s))
  frame : ∀ t ∈ U, HorizontalFrame V.label (V.H i ∘ fun s => g (t + s)) (fun s => B (t + s))

variable {Z Y : Subvariety X}

private theorem exists_period_piece {x : X} {d : ℕ} (hYZ : Y ≤ Z)
    (A : M.LocalPlot (Y : Set X) x d) :
    ∃ c : V.PeriodPiece Z, M.Near x (fun y => y ∈ (Y : Set X) → y ∈ c.g '' c.U) := by
  have hi := V.covers x
  obtain ⟨B, hb⟩ := V.transversality x d A.g A.plot
    (A.plot.eventually_of_near (A.center.symm ▸ V.openPatch x x hi))
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp (A.lands.and (V.eventually_marked_local_plot A hi hb))
  let c : V.PeriodPiece Z :=
    { d := d
      U := U
      g := A.g
      i := x
      B := B
      isOpen := ho
      lands := fun _ ht => hYZ (hU ht).1
      marked := fun _ ht => (hU ht).2.2.2.1
      plot := fun _ ht => (hU ht).2.1
      frame := fun _ ht => (hU ht).2.2.2.2 }
  refine ⟨c, A.near_on_of_eventually (A.center ▸ A.lands.self_of_nhds) ?_⟩
  filter_upwards [ho.mem_nhds hz] with t ht
  exact ⟨t, ht, rfl⟩

private theorem countable_period_pieces_of_localPlots (hYZ : Y ≤ Z) {S : Set X}
    (hS : S ⊆ (Y : Set X)) (hp : ∀ x ∈ S, ∃ d, Nonempty (M.LocalPlot (Y : Set X) x d)) :
    ∃ C : Set (V.PeriodPiece Z), C.Countable ∧ ∀ x ∈ S, ∃ c ∈ C, x ∈ c.g '' c.U := by
  let A := M.value ⁻¹' S
  have he (z : A) : ∃ c : V.PeriodPiece Z,
      ∀ᶠ w in 𝓝 z.val, M.value w ∈ (Y : Set X) → M.value w ∈ c.g '' c.U := by
    obtain ⟨_, ⟨L⟩⟩ := hp (M.value z.val) z.property
    obtain ⟨c, hc⟩ := V.exists_period_piece hYZ L
    exact ⟨c, (M.eventually_point_iff (M.value z.val) _).mpr hc⟩
  choose c hc using he
  let W (z : A) := {w | M.value w ∈ (Y : Set X) → M.value w ∈ (c z).g '' (c z).U}
  obtain ⟨T, hT, ht⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_nhds_subcover'
    (fun z hz => W ⟨z, hz⟩) (fun z hz => hc ⟨z, hz⟩)
  refine ⟨c '' T, hT.image c, fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (ht (show M.point x ∈ A from hx))
  exact ⟨c z, ⟨z, hz, rfl⟩, hzx (hS hx)⟩

/-- Cover a dense open subset by countably many marked pieces and
repeat on smaller irreducible closed subsets of its complement.
No connectedness of the resulting cover is asserted. -/
theorem countable_period_pieces [IrreducibleSpace X] (Z : Subvariety X) :
    ∃ C : Set (V.PeriodPiece Z), C.Countable ∧
      ∀ x ∈ (Z : Set X), ∃ c ∈ C, x ∈ c.g '' c.U := by
  letI := M.noetherian
  letI : WellFoundedLT (Subvariety X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety X => (⟨Y, Y.isClosed⟩ : Closeds X))
      (fun _ _ h => h)
  have wf : WellFounded ((· < ·) : Subvariety X → Subvariety X → Prop) := wellFounded_lt
  suffices ∀ Y : Subvariety X, Y ≤ Z → ∃ C : Set (V.PeriodPiece Z), C.Countable ∧
      ∀ x ∈ (Y : Set X), ∃ c ∈ C, x ∈ c.g '' c.U from this Z le_rfl
  intro Y
  induction Y using wf.induction with
  | h Y ih =>
    intro hYZ
    obtain ⟨D, hD, hn, hp⟩ := M.generic_immersedPlot Y
    obtain ⟨C, hc, hc'⟩ := V.countable_period_pieces_of_localPlots hYZ
      (S := (Y : Set X) \ D) diff_subset (fun x hx => by
        obtain ⟨L⟩ := hp x hx.1 hx.2
        exact ⟨_, ⟨L.toLocalPlot⟩⟩)
    obtain ⟨S, hs, hcl, hir, he⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (Y.isClosed.inter hD)
    let W (t : S) : Subvariety X := ⟨t.val, hir _ t.property, hcl _ t.property⟩
    have hW (t : S) : W t < Y := by
      have h : t.val ⊆ (Y : Set X) ∩ D := he.symm ▸ subset_sUnion_of_mem t.property
      exact lt_iff_le_not_ge.mpr ⟨h.trans inter_subset_left,
        fun hy => hn (fun _ hx => (h (hy hx)).2)⟩
    choose E hE hE' using fun t => ih (W t) (hW t) ((hW t).le.trans hYZ)
    letI := hs.countable.to_subtype
    refine ⟨C ∪ ⋃ t, E t, hc.union (countable_iUnion hE), fun x hx => ?_⟩
    by_cases hxD : x ∈ D
    · obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (he ▸ (show x ∈ (Y : Set X) ∩ D from ⟨hx, hxD⟩))
      obtain ⟨c, hct, hxc⟩ := hE' ⟨t, ht⟩ x hxt
      exact ⟨c, Or.inr (mem_iUnion.mpr ⟨⟨t, ht⟩, hct⟩), hxc⟩
    · obtain ⟨c, hcc, hxc⟩ := hc' x ⟨hx, hxD⟩
      exact ⟨c, Or.inl hcc, hxc⟩

end ZilberPink.Coordinates.Variation
