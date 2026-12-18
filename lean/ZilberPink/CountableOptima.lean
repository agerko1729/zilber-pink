import ZilberPink.CountableCurve

/-!
# Optima as components of intersections with special subvarieties

Enlarge an optimum to a special subvariety with the same group
dimension. Equality of orbit dimensions on this pair forces the
optimum to be a component of the intersection with the input.
For closed inputs, countability of the special subvarieties gives
countability of the optima by Noetherianity.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable (V : Variation M r) {A : Set X} {Z Y : Subvariety X}

/-- Finite dimension suffices for special enlargement. -/
theorem exists_special_above (hfin : Order.height (whole X) < ⊤) (Z : Subvariety X) :
    ∃ Y ∈ V.data.special, Z ≤ Y ∧ V.data.g Y = V.data.g Z := by
  have hd := sdim_strictMono hfin
  obtain ⟨Y, ⟨hg, hm⟩, hle⟩ :=
    exists_maximal_above sdim {Y | V.data.g Y = V.data.g Z} (sdim (whole X))
      (fun W _ => hd.monotone (le_whole W)) (fun _ _ _ _ hlt => hd hlt) (x := Z) rfl
  exact ⟨Y, fun W hlt he => hm W (he.trans hg) hlt, hle, hg⟩

/-- In any enlargement with unchanged group dimension and an
analytic cover, further growth inside the input would strictly
decrease the defect, contrary to optimality. -/
theorem optimum_maximal_of_group_eq (hfin : Order.height (whole X) < ⊤)
    (hc : AnalyticCover M (Y : Set X)) (hz : Z ∈ optima V.data.e (inside A))
    (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) :
    Z ∈ maximalMembers (inside (A ∩ (Y : Set X))) := by
  refine ⟨fun _ hx => ⟨hz.1 hx, hle hx⟩, fun W hw hlt => ?_⟩
  have ha := V.domain_eq_of_analyticCover hc hle hg
  have haw := V.domain_mono (show W ≤ Y from fun _ hx => (hw hx).2)
  have hd := sdim_strictMono hfin hlt
  have he := hz.2 W (fun _ hx => (hw hx).1) hlt
  change V.data.a Z - sdim Z < V.data.a W - sdim W at he
  omega

/-- Every optimum is maximal in the intersection with a special
subvariety of the same group dimension. -/
theorem optimum_component (hs : M.Smooth)
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) (hz : Z ∈ optima V.data.e (inside A)) :
    ∃ Y ∈ V.data.special, V.data.g Y = V.data.g Z ∧
      Z ∈ maximalMembers (inside (A ∩ (Y : Set X))) := by
  obtain ⟨Y, hy, hle, hg⟩ := V.exists_special_above hs.1 Z
  exact ⟨Y, hy, hg, V.optimum_maximal_of_group_eq hs.1 (hc Y) hz hle hg.symm⟩

theorem countable_optima_of_countable_special (hs : M.Smooth)
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hsp : V.data.special.Countable) (hA : IsClosed A) : (optima V.data.e (inside A)).Countable := by
  letI := M.noetherian
  have h : (⋃ Y ∈ V.data.special, maximalMembers (inside (A ∩ (Y : Set X)))).Countable :=
    hsp.biUnion fun Y _ => (finite_maximalMembers_inside (hA.inter Y.isClosed)).countable
  apply h.mono
  intro Z hz
  obtain ⟨Y, hy, _, hm⟩ := V.optimum_component hs hc hz
  exact mem_iUnion₂.mpr ⟨Y, hy, hm⟩

/-- Countability in arbitrary dimension using closed transported loci. -/
theorem countable_optima (hs : M.Smooth) (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hV : V.ClosedTransported) (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_of_countable_special hs hc (V.countable_special hc hV) hA

/-- On a covered smooth curve, the rank is arbitrary and no
closedness assumption on transported loci is required. -/
theorem countable_optima_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hc : AnalyticCover M univ) (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_of_countable_special hs (ProjectiveModel.analyticCover_of_dim_le_one hs hd.le hc)
    (V.countable_special_curve hs hd hc) hA

end Variation

theorem AffineLine.countable_optima (F : Finset ℂ) (V : Variation (AffineLine.model F) r)
    {A : Set (AffineLine.Space F)} (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_curve (AffineLine.smooth F) (AffineLine.sdim_whole F)
    (AffineLine.analyticCover F (whole _)) hA

end ZilberPink.Coordinates
