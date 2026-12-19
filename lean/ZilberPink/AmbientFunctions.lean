import ZilberPink.AnalyticOpenChart

/-!
# The sheaf on a subset of a finite-dimensional complex vector space
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

open ComplexGerms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Set E} {x : S} {k : ℕ}

def ExtendsAt (x : S) (v : S → ℂ) : Prop :=
  ∃ f : E → ℂ, AnalyticAt ℂ f x.val ∧ f ∘ Subtype.val =ᶠ[𝓝 x] v

omit [FiniteDimensional ℂ E] in
theorem extendsAt_iff {d : ℕ} (e : E ≃L[ℂ] Vec d) (v : S → ℂ) :
    ExtendsAt x v ↔ FactorsAt (B := TopCat.of S) (e ∘ Subtype.val) x v := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f ∘ e.symm,hf.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    filter_upwards [he] with y hy
    exact (congrArg f (e.symm_apply_apply y.val)).trans hy
  rintro ⟨f,hf,he⟩
  change AnalyticAt ℂ f (e x.val) at hf
  exact ⟨f ∘ e,hf.comp (e.analyticAt _),he⟩

def ambient (S : Set E) : AnalyticFunctions (TopCat.of S) where
  test := ExtendsAt
  chart x := by
    let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
    exact ⟨_,e ∘ Subtype.val,(e.continuous.comp continuous_subtype_val).continuousAt,
      Eventually.of_forall fun _ v => extendsAt_iff e v⟩

theorem regular_ambient (hr : RegularAt S x.val k) : (ambient S).Regular x k := by
  classical
  obtain ⟨ψ,q,hψ,hq,he,hu,hv⟩ := hr
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let g : Vec k → S := fun t => if h : ψ t ∈ S then ⟨ψ t,h⟩ else x
  have hm (t) (ht : ψ t ∈ S) : (g t).val = ψ t := by simp only [g,dif_pos ht]
  have ha : Continuous (e ∘ (Subtype.val : S → E)) := e.continuous.comp continuous_subtype_val
  apply (ambient S).regular_of_coordinates (a := e ∘ Subtype.val) (q := q ∘ e.symm) (g := g)
    (.of_forall fun _ => ⟨ha.continuousAt,extendsAt_iff e⟩)
    (hq.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)) (Subtype.ext ((hm _ hu.self_of_nhds.1).trans he))
  · filter_upwards [hψ.eventually_analyticAt,eventually_eventually_nhds.mpr hu] with t ht hb
    have hg : ψ =ᶠ[𝓝 t] Subtype.val ∘ g := hb.mono fun u hh => (hm u hh.1).symm
    have hf := ht.congr hg
    refine ⟨tendsto_subtype_rng.mpr hf.continuousAt,(e.analyticAt _).comp hf,?_⟩
    change q (e.symm (e (g t).val)) = t
    rw [e.symm_apply_apply,hm _ hb.self_of_nhds.1]
    exact hb.self_of_nhds.2
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hv] with y hy
  change g (q (e.symm (e y.val))) = y
  rw [e.symm_apply_apply]
  have hy' := hy y.2
  exact Subtype.ext ((hm _ (hy'.symm ▸ y.2)).trans hy')

end AnalyticFunctions
end
end ZilberPink.Coordinates
