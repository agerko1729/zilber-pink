import ZilberPink.GOTransport
import ZilberPink.UFImageDimension
import ZilberPink.ABXCuts
import ZilberPink.SPProductPlot
import ZilberPink.PeriodFiberRanks

/-!
# Local parameters for the image of a regular map that distinguish its fibers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel.RegularInCharts

variable {f : X → T} (hf : M.RegularInCharts N f) (Y : Subvariety X)

theorem exists_image_coordinates :
    ∃ (U : Set X) (F : X → Vec (Order.height (hf.imageClosure Y)).toNat),
      IsOpen (M.value ⁻¹' U) ∧ (∀ x ∈ U, M.GermAnalytic F x) ∧
      ¬ IsMeagre (F '' ((Y : Set X) ∩ U)) ∧
      ∀ x ∈ (Y : Set X) ∩ U, ∀ y ∈ (Y : Set X) ∩ U, F x = F y ↔ f x = f y := by
  let Z := hf.imageClosure Y
  obtain ⟨x, hx, hn⟩ := hf.exists_near_plot_lifts Y
  obtain ⟨E, hE, hne, hreg⟩ := N.generic_immersedPlot_on Z
  have hcl : N.point x ∈ closure (N.value ⁻¹' ((Z : Set T) \ E)) := by rwa [N.closure_diff hE hne]
  have hv {P : T → Prop} (h : N.Near x P) : ∀ᶠ z in 𝓝 (N.point x), P (N.value z) :=
    (N.eventually_point_iff x (fun z => P (N.value z))).mpr h
  obtain ⟨u, ⟨hu, hue⟩, hl⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually (hv hn)).exists
  obtain ⟨A⟩ := hreg (N.value u) hu hue
  obtain ⟨g, hg, hY, he⟩ := hl _ A.g A.center A.plot A.lands
  let q := A.q ∘ N.chart A.j
  have hq := A.toLocalPlot.germAnalytic_parameters.near.and A.recovers
  obtain ⟨O,hO,ho,huO⟩ := mem_nhds_iff.mp ((N.eventually_point_iff (N.value u) (fun t =>
    N.GermAnalytic q (N.value t) ∧ (N.value t ∈ (Z : Set T) →
      N.rep (N.value t) A.j ≠ 0 ∧ A.g (q (N.value t)) = N.value t))).mpr hq)
  let U := (N.point ∘ f) ⁻¹' O
  refine ⟨U,q ∘ f,ho.preimage hf.onPoints.continuous,fun t ht => hf.pull_germAnalytic (hO ht).1,?_,?_⟩
  · have hh : (q ∘ f) '' ((Y : Set X) ∩ U) ∈ 𝓝 0 := by
      have hw := A.plot.continuousAt_point.eventually (ho.mem_nhds (show N.point (A.g 0) ∈ O by rw [A.center];exact huO))
      filter_upwards [hY,he,hw,A.eventually_parameters] with t ht he' hw' ha
      change f (g t) = A.g t at he'
      exact ⟨g t,⟨ht,show N.point (f (g t)) ∈ O from he'.symm ▸ hw'⟩,(congrArg q he').trans ha⟩
    obtain ⟨W,hW,hw,h₀⟩ := mem_nhds_iff.mp hh
    exact fun hm => not_isMeagre_of_isOpen hw ⟨_,h₀⟩ (hm.mono hW)
  have hb (t) (ht : t ∈ (Y : Set X) ∩ U) : A.g (q (f t)) = f t :=
    ((hO ht.2).2 (subset_closure ⟨t,ht.1,rfl⟩)).2
  exact fun t ht v hv => ⟨fun h => (hb t ht).symm.trans ((congrArg A.g h).trans (hb v hv)),congrArg q⟩

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates
