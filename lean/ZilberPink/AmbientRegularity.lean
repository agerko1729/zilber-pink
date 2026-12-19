import ZilberPink.AmbientFunctions

/-!
# Regular analytic germs have exactly the charts of the ambient function sheaf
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

theorem regularAt_iff_coordinates : RegularAt S x.val k ↔ (ambient S).HasCoordinates x k := by
  rw [← regular_iff_coordinates]
  refine ⟨regular_ambient,?_⟩
  rintro ⟨f,g,hf,hg,he,hi⟩
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by
    have hd := hi.self_of_nhds.2.2.1
    rwa [hf,ContinuousAt,hg] at hd
  have hs (v : S → ℂ) : (ambient S).test x v ↔ AnalyticAt ℂ (v ∘ g) 0 := by
    rw [test_iff_sections,hi.self_of_nhds.2.2.2,hf]
  have hu (i : Fin k) : ExtendsAt x (fun y => f y i) :=
    (hs _).mpr ((analyticAt_pi_iff.mp analyticAt_id i).congr (he.mono fun t h => congrFun h.symm i))
  choose q hq hh using hu
  let F := fun t => fun i => q i t
  have hw : F ∘ Subtype.val =ᶠ[𝓝 x] f := (eventually_all.mpr hh).mono fun _ h => funext h
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let G := (Subtype.val : S → E) ∘ g
  have hG : AnalyticAt ℂ (e ∘ G) 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    apply (hs (fun y => e y.val i)).mp
    exact ⟨fun t => e t i,analyticAt_pi_iff.mp (e.analyticAt _) i,EventuallyEq.rfl⟩
  have ha : AnalyticAt ℂ G 0 := ((e.symm.analyticAt _).comp hG).congr
    (Eventually.of_forall fun t => e.symm_apply_apply (G t))
  refine ⟨G,F,ha,analyticAt_pi_iff.mpr hq,congrArg Subtype.val hg,?_,?_⟩
  · filter_upwards [ht.eventually hw,he] with t h h'
    exact ⟨(g t).2,h.trans h'⟩
  apply eventually_nhdsWithin_iff.mp
  apply (eventually_nhds_subtype_iff S x _).mp
  filter_upwards [hw,hi] with y hy h'
  exact congrArg Subtype.val ((congrArg g hy).trans h'.1)

end AnalyticFunctions
end
end ZilberPink.Coordinates
