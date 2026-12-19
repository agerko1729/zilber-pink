import ZilberPink.ArcResolutionSource
import ZilberPink.ArcResolutionRefine

/-!
# Approaching a projective model through holomorphic punctured charts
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

omit [Nonempty X] in
theorem exists_punctured_vector (h : Resolves) {x : Vec n} (hx : x ≠ 0)
    {F : Ultrafilter (Vec n)} (hF : (F : Filter _) ≤ 𝓝 x) (hV : M.repCone ∈ F) :
    ∃ (k : ℕ) (g : Vec k → Vec n), AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      ∀ u ∈ Metric.ball 0 1, u ∈ torus k → g u ∈ M.repCone ∧ g u ≠ 0 := by
  classical
  obtain ⟨P⟩ := (inferInstance : Nonempty M.ConePresentation)
  have he : ∀ᶠ v in (F : Filter _), v ∈ P.C ∧ v ∉ P.D ∧ v ≠ 0 := by
    filter_upwards [hV,hF (eventually_ne_nhds hx)] with y hy hn
    obtain ⟨hc,hd⟩ := (P.model y hn).mpr (hy.resolve_left hn)
    exact ⟨hc,hd,hn⟩
  obtain ⟨k,g,hg,h₀,hm,hq⟩ := h.unit hF {P.C,P.D,{0}} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact P.algebraicC.zerosAt _
    · exact P.algebraicD.zerosAt _
    exact AlgebraicCone.origin.zerosAt _)
  refine ⟨k,g,hg,h₀,hm,fun u hu ht => ?_⟩
  have hc := (hq u hu ht P.C (by simp)).mpr (he.mono fun _ hh => hh.1)
  have hd : g u ∉ P.D := fun hn =>
    (Filter.nonempty_of_mem (inter_mem ((hq u hu ht P.D (by simp)).mp hn) he)).elim fun _ hh => hh.2.2.1 hh.1
  have hn : g u ≠ 0 := fun hn =>
    (Filter.nonempty_of_mem (inter_mem ((hq u hu ht {0} (by simp)).mp hn) he)).elim fun _ hh => hh.2.2.2 hh.1
  exact ⟨.inr ((P.model _ hn).mp ⟨hc,hd⟩),hn⟩

end ProjectiveModel
end
end ZilberPink.Coordinates
