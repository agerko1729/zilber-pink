import ZilberPink.PeriodCornerDominant
import ZilberPink.ArcResolutionVector

/-!
# The projection of the nonzero cone has local sections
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

variable (M : ProjectiveModel X n)

theorem cone_image_interior {v : Vec n} {U : Set (Vec n)}
    (hv : v ∈ M.repCone \ {0}) (hu : U ∈ 𝓝[M.repCone \ {0}] v) :
    (interior ((M.point ∘ M.vectorPoint) '' U)).Nonempty := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv.2 (funext h)
  let x := M.vectorPoint v
  obtain ⟨hj',he⟩ := M.vectorPoint_chart hv.1 hj
  let s := fun y : M.Points => v j • M.chart j (M.value y)
  have hc : ContinuousAt s (M.point x) := continuousAt_const.smul (M.continuousAt_chart hj')
  have hs : s (M.point x) = v := by
    change v j • M.chart j x = v
    rw [he]
    exact funext fun i => mul_div_cancel₀ _ hj
  have hn : ∀ᶠ y in 𝓝 (M.point x), s y ∈ M.repCone \ {0} ∧ M.point (M.vectorPoint (s y)) = y := by
    have hh := hc.eventually_ne (show s (M.point x) ≠ 0 by rw [hs]; exact hv.2)
    filter_upwards [hh] with t ht
    have hq : s t = (v j / M.rep (M.value t) j) • M.rep (M.value t) := by
      ext i
      change v j * (M.rep (M.value t) i / M.rep (M.value t) j) = (v j / M.rep (M.value t) j) * M.rep (M.value t) i
      ring
    have hne : v j / M.rep (M.value t) j ≠ 0 := fun h => ht (by rw [hq,h,zero_smul])
    have hm : s t ∈ M.coneOf {M.value t} := .inr ⟨_,rfl,_,hne,hq⟩
    have h' := M.coneOf_subset_repCone _ hm
    exact ⟨⟨h',ht⟩,congrArg M.point ((M.vectorPoint_mem h' ht).mp hm)⟩
  have ht : Tendsto s (𝓝 (M.point x)) (𝓝[M.repCone \ {0}] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs ▸ hc.tendsto,hn.mono fun _ h => h.1⟩
  refine ⟨M.point x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ht.eventually hu,hn] with y hy he
  exact ⟨s y,hy,he.2⟩

end ProjectiveModel
end
end ZilberPink.Coordinates
