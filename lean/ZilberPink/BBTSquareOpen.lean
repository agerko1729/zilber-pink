import ZilberPink.BBTSquareSlopes
import ZilberPink.DomainFunctions

/-!
# Filling an ordered pair of upper half-planes at domain rank two
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates DomainQuotient Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {D : Set Flags}

def flag (u : upper) : Flags := ⟨frame u.val,frame_flag u.property⟩

theorem continuous_flag : Continuous flag := by
  have h : Continuous frame := continuous_iff_continuousAt.mpr fun u => (analytic_frame u).continuousAt
  exact (h.comp continuous_subtype_val).subtype_mk _

theorem mem_of_flagInvariant (hf : FlagInvariant D) {A B : Flags} (hA : A ∈ D)
    (he : ∀ p, step label B.val p = step label A.val p) : B ∈ D := by
  obtain ⟨B',hB,he'⟩ := hf _ ⟨A,hA,rfl⟩ _ B.property.1 he
  exact (Subtype.ext he' : B' = B) ▸ hB

private theorem map_of_inverse {f g : Vec 2 → Vec 2} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g (f 0))
    (he : g ∘ f =ᶠ[𝓝 0] id) : map f (𝓝 0) = 𝓝 (f 0) := by
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 hg.differentiableAt hf.differentiableAt,fderiv_id] at hh
  have hi : Injective (fderiv ℂ f 0).toLinearMap :=
    LeftInverse.injective (show LeftInverse (fderiv ℂ g (f 0)) (fderiv ℂ f 0) from DFunLike.congr_fun hh)
  exact hf.hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))

variable (hf : FlagInvariant D) (hd : ∀ C : D, ∃ u, Displays C.val.val u)
    (hc : ∀ C : D, Nonempty (DomainQuotient.Parameter C 2))

include hf hd hc in
theorem open_flags : IsOpen (flag ⁻¹' D) := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  let C : D := ⟨flag u,hu⟩
  obtain ⟨P⟩ := hc C
  let f := fun t => slopes (P.lift t).val.val
  have h₀ : (P.lift 0).val.val = frame u.val := by rw [P.center]; rfl
  have ha : AnalyticAt ℂ f 0 := (analytic_slopes _).comp_of_eq P.analytic h₀
  have hz : f 0 = u.val := (congrArg slopes h₀).trans (slopes_frame _)
  let g := P.param ∘ frame
  have hg : AnalyticAt ℂ g (f 0) := by
    rw [hz]
    exact P.analyticParam.comp_of_eq (analytic_frame _) rfl
  have hg₀ : g (f 0) = 0 := by rw [hz]; exact P.param_center
  have he : ∀ᶠ t in 𝓝 0, Displays (P.lift t).val.val (f t) ∧ frame (f t) ∈ frames D := by
    have ht := P.analytic.continuousAt.tendsto
    rw [h₀] at ht
    filter_upwards [ht.eventually (eventually_slopes _)] with t ht
    obtain ⟨v,hv⟩ := hd (P.lift t)
    have h : Displays (P.lift t).val.val (f t) := by rw [show f t = v from ht v hv]; exact hv
    exact ⟨h,hf _ ⟨_,(P.lift t).property,rfl⟩ _ (frame_flag h.1).1 (fun p => (h.2 p).symm)⟩
  let A : Vec 2 → D := fun t => if h : frame (f t) ∈ frames D then ⟨h.choose,h.choose_spec.1⟩ else C
  have hA : (fun t => (A t).val.val) =ᶠ[𝓝 0] frame ∘ f := by
    filter_upwards [he] with t ht
    simp only [A,dif_pos ht.2]
    exact ht.2.choose_spec.2
  have ht : Tendsto A (𝓝 0) (𝓝 C) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun t => (A t).val.val) _ (𝓝 (frame u.val))
    rw [← hz]
    exact (tendsto_congr' hA).mpr ((analytic_frame _).comp ha).continuousAt.tendsto
  have hinv : g ∘ f =ᶠ[𝓝 0] id := by
    obtain ⟨U,hU,hh⟩ := P.unique
    have hgu : Tendsto (g ∘ f) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_apply,hg₀] using (hg.comp ha).continuousAt.tendsto
    filter_upwards [ht.eventually P.recovers,hA,he,hgu.eventually hU,hU] with t hr hAt hdt hu₁ hu₂
    rw [hAt] at hr
    exact hh _ hu₁ t hu₂ (fun p => (hr p).trans (hdt.1.2 p).symm)
  have hm := map_of_inverse ha hg hinv
  have hs : ∀ᶠ v in 𝓝 u.val, frame v ∈ frames D := by
    rw [← hz,← hm,eventually_map]
    exact he.mono fun _ h => h.2
  filter_upwards [(continuous_subtype_val.tendsto u).eventually hs] with v hv
  obtain ⟨B,hB,he⟩ := hv
  change flag v ∈ D
  exact (Subtype.ext he : B = flag v) ▸ hB

include hf hd hc in
theorem all_flags (hD : IsClosed D) (hn : D.Nonempty) (v : upper) : flag v ∈ D := by
  letI : PreconnectedSpace upper := Subtype.preconnectedSpace convex_upper.isPreconnected
  have hp : (flag ⁻¹' D).Nonempty := by
    obtain ⟨C,hC⟩ := hn
    obtain ⟨u,hu⟩ := hd ⟨C,hC⟩
    exact ⟨⟨u,hu.1⟩,mem_of_flagInvariant hf hC fun p => (hu.2 p).symm⟩
  have he := IsClopen.eq_univ ⟨hD.preimage continuous_flag,open_flags hf hd hc⟩ hp
  change v ∈ flag ⁻¹' D
  rw [he]
  exact mem_univ _

end
end ZilberPink.Legendre.ModularSquare
