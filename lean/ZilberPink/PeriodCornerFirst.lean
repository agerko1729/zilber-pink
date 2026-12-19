import ZilberPink.PeriodCornerOpen
import ZilberPink.ArcResolutionSource
import ZilberPink.PeriodCornerConnected

/-!
# A full-dimensional chart above a prescribed approach on the affine cone
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms
variable [Nonempty X] {A : Set X}

variable (M : ProjectiveModel X n) {F : Ultrafilter (Vec n)} {v : Vec n}

theorem dominant_lift (hv : v ≠ 0) (hF : (F : Filter _) ≤ 𝓝 v) (hA : M.coneOf A ∈ F) :
    ∃ (d : ℕ) (I : Set (Fin d)) (g : Vec d → Vec n),
      AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 = v ∧ (F : Filter _) ≤ Filter.map g (𝓝[box I] 0) ∧
      (interior ((M.point ∘ M.vectorPoint ∘ g) '' box I)).Nonempty ∧
      ∀ t ∈ box I, M.AnalyticSource (M.vectorPoint ∘ g) t ∧ (g t ∈ M.coneOf A ↔ M.vectorPoint (g t) ∈ A) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty M.ConePresentation)
  have he : P.C \ (P.D ∪ {0}) = M.repCone \ {0} := by
    ext t
    by_cases h : t = 0
    · simp [h]
    have hh := P.model t h
    simpa [repCone,h] using hh
  have hm : M.repCone \ {0} ∈ F := inter_mem (mem_of_superset hA (M.coneOf_subset_repCone _))
    (hF (eventually_ne_nhds hv))
  obtain ⟨d,I,g,hg,h₀,hf,hh,y,hy,hu⟩ := dominant_box hF (P.algebraicC.zerosAt _)
    ((P.algebraicD.zerosAt _).union (AlgebraicCone.origin.zerosAt _)) (he.symm ▸ hm)
  rw [he] at hh hy hu
  refine ⟨d,I,g,hg,h₀,hf,?_,?_⟩
  · simpa only [← image_comp,comp_assoc] using M.cone_image_interior hy hu
  intro t ht
  exact ⟨M.vectorPoint_source (hg t ht.1) ((open_box I).eventually_mem ht |>.mono fun _ hy => (hh hy).1) (hh ht).2,
    M.vectorPoint_mem (hh ht).1 (hh ht).2⟩

end ProjectiveModel
end
end ZilberPink.Coordinates
