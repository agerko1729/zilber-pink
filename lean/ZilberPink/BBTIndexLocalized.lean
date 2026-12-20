import ZilberPink.BBTIndexTrace

/-!
# Localizing a germ at one point of a finite fiber
-/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {B : LineProjection Ω} {f g : Ω → ℂ} {x : Ω}

def Admissible (B : LineProjection Ω) (f : Ω → ℂ) (x : Ω) : Prop :=
  ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, y ∈ B.good → B.Germ f y

theorem admissible_const (B : LineProjection Ω) (t : ℂ) (x : Ω) : B.Admissible (fun _ => t) x :=
  ⟨continuousAt_const,.of_forall fun _ _ => ⟨fun _ => t,analyticAt_const,.rfl⟩⟩

theorem Admissible.congr (h : B.Admissible f x) (he : g =ᶠ[𝓝 x] f) : B.Admissible g x := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  filter_upwards [h.2,he.eventually_nhds] with y hy hh hu
  obtain ⟨a,ha,he'⟩ := hy hu
  exact ⟨a,ha,(show g =ᶠ[𝓝 y] f from hh).trans he'⟩

theorem Admissible.localize [T2Space Ω] (h : B.Admissible f x) :
    ∃ v : Ω → ℂ, B.NearFiber (B.j x) v ∧ v =ᶠ[𝓝 x] f ∧ ∀ y, B.j y = B.j x → y ≠ x → v y = 0 := by
  classical
  let T := B.j ⁻¹' {B.j x} \ {x}
  letI : Finite T := ((B.finite (B.j x)).subset diff_subset).to_subtype
  choose U V ho hp hu hv hd using fun t : T => t2_separation (show x ≠ t.val from Ne.symm t.property.2)
  let W := {y | ∀ t, y ∈ U t}
  have hw : W ∈ 𝓝 x := eventually_all.mpr fun i => (ho i).mem_nhds (hu i)
  let v := fun y => if y ∈ W then f y else 0
  have hx : v =ᶠ[𝓝 x] f := by filter_upwards [hw] with y hy; exact if_pos hy
  have hn (t : T) : v =ᶠ[𝓝 t.val] fun _ => 0 := by
    filter_upwards [(hp t).mem_nhds (hv t)] with y hy
    exact if_neg (fun he => Set.disjoint_left.mp (hd t) (he t) hy)
  refine ⟨v,fun y hy => ?_,hx,fun y hy he => (hn ⟨y,hy,he⟩).self_of_nhds⟩
  by_cases he : y = x
  · subst y
    exact h.congr hx
  exact (B.admissible_const 0 y).congr (hn ⟨y,hy,he⟩)

end
end ZilberPink.RiemannCover.LineProjection
