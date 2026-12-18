import ZilberPink.GenericContainment
import ZilberPink.SpecialGerm

namespace ZilberPink.Coordinates.Variation

open Set Module

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i j x : X} {G : Set (Mat r)}

theorem flagOrbit_subset_transported (hi : x ∈ V.patch i) (hx : x ∈ V.transported j G) :
    V.flagOrbit i x ⊆ V.transported j G := by
  obtain ⟨e, he, hQ, hG⟩ := (V.mem_transported_iff hi).mp hx
  rintro y ⟨hy, T, hT, hf⟩
  have hle : V.markedGroup i y ⊆ V.markedGroup i x :=
    pointGroup_le_of_flag_orbit (V.markedGroup_rational hi)
      (V.polarized i x hi) (V.polarized i y hy) (torus_le_pointGroup _ _ _) hT hf
  exact ⟨i, hy, e, he, hQ, fun _ ha => hG (hle ha)⟩

variable [IrreducibleSpace X] {Z : Subvariety X}

theorem exists_closed_exceptional_orbit (hs : Z ∈ V.data.special) (hV : V.ClosedTransported)
    (hc : AnalyticCover M (Z : Set X)) :
    ∃ A : Set X, IsClosed A ∧ ¬ (Z : Set X) ⊆ A ∧
      ∀ x ∈ (Z : Set X), ∀ i, x ∈ V.patch i → V.flagOrbit i x ⊆ (Z : Set X) ∪ A := by
  obtain ⟨y, hy, hmax⟩ := (V.group_isGreatest Z).1
  have hi := V.covers y
  have hG := V.markedGroup_rational hi
  have hd : finrank ℂ (lieSpace hG) = V.data.g Z := (V.chart_finrank hi).symm.trans hmax
  obtain ⟨A, hA, hn, hsub⟩ := V.separate_closed hs (hV y y hi)
    (fun _ hx => (V.transported_rank hG hx).trans_eq hd)
  have hZ := V.subset_transported_of_max hc hy hi hmax
  exact ⟨A, hA, hn, fun _ hx _ hj => (V.flagOrbit_subset_transported hj (hZ hx)).trans hsub⟩

theorem exists_closed_exceptional_isolated (hs : Z ∈ V.data.special) (hV : V.ClosedTransported)
    (hc : AnalyticCover M (Z : Set X)) :
    ∃ A : Set X, IsClosed A ∧ ¬ (Z : Set X) ⊆ A ∧
      ∀ x ∈ (Z : Set X), x ∉ A → V.dimPointLie x = V.data.g Z →
        ∀ i, x ∈ V.patch i → V.Isolated Z i x := by
  obtain ⟨A, hA, hn, horb⟩ := V.exists_closed_exceptional_orbit hs hV hc
  refine ⟨A, hA, hn, fun x hx hxa hmax i hi => ?_⟩
  exact ⟨hx, hi, hmax, V.orbit_of_max_group (V.rankCover_of_analytic hc) hx hmax,
    A, hA, hxa, horb x hx i hi⟩

end ZilberPink.Coordinates.Variation
