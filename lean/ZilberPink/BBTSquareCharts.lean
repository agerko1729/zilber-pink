import ZilberPink.BBTSquareParameter
import ZilberPink.BBTProductDescent

/-!
# Analytic charts on the product of modular quotients
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates DomainQuotient Set Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {D : Set Flags} (hD : FullDomain D)

theorem analytic_inverse {v : DomainQuotient level D → ℂ} {t : Vec 2}
    (hv : Holomorphic univ ((jPlane hD).symm t) v)
    (hc : ∀ᶠ y in 𝓝 ((jPlane hD).symm t), ContinuousAt v y) :
    AnalyticAt ℂ (v ∘ (jPlane hD).symm) t := by
  obtain ⟨x,hx,rfl⟩ := exists_jPair t
  let i := Patch.pick ∘ x
  have hi : ∀ k, x k ∈ (i k).region := fun k => Patch.covers (hx k).1 (hx k).2
  change Holomorphic _ ((invariantEquiv hD).symm _) _ at hv
  rw [inverse_jPair hD i hi] at hv
  obtain ⟨F,hF,he⟩ := (holomorphic_at_project isometry hD.saturated _ _ _).mp hv
  refine Coordinates.analyticAt_of_comp_open (analyticAt_jPair hx) ?_ (map_nhds_jPair hx) ?_
  · apply (hF.comp_of_eq (jLift_analytic hD i hi) rfl).congr
    filter_upwards [near_region i hi,(jLift_continuous hD i hi).eventually he] with y hy he
    change F _ = v ((invariantEquiv hD).symm (jPair y))
    rw [inverse_jPair hD i hy]
    exact he (mem_univ _)
  exact (((jPlane hD).symm.continuous.tendsto _).eventually hc).mono fun _ hy =>
    hy.comp (jPlane hD).symm.continuous.continuousAt

theorem analytic_coord {y : DomainQuotient level D} {k : ℕ} (L : EmbeddingChart y k) :
    AnalyticAt ℂ (L.coord ∘ (jPlane hD).symm) (invariant y) := by
  have he : (jPlane hD).symm (invariant y) = y := (jPlane hD).symm_apply_apply _
  apply AnalyticAt.pi
  intro i
  let v := fun t => L.coord t i
  have hv : Holomorphic univ ((jPlane hD).symm (invariant y)) v := by
    rw [he]
    exact (L.holomorphic _ L.mem).component i
  apply analytic_inverse hD hv
  rw [he]
  exact (L.isOpen.eventually_mem L.mem).mono fun t ht =>
    (continuous_apply i).continuousAt.comp (L.continuous t ht)

/-- The two modular functions provide one chart on the entire quotient. -/
def chart (x : DomainQuotient level D) : EmbeddingChart x 2 where
  coord := invariant
  recover := (jPlane hD).symm
  region := univ
  isOpen := isOpen_univ
  mem := mem_univ _
  continuous _ _ := (continuous_invariant hD).continuousAt
  continuous_recover := (jPlane hD).symm.continuous.continuousOn
  left_inv y _ := (jPlane hD).symm_apply_apply y
  holomorphic y _ := holomorphic_invariant hD y
  factors y _ A v hv := by
    obtain ⟨k,⟨L⟩⟩ := hD.charts y
    obtain ⟨f,hf,he⟩ := L.factors _ L.mem A v hv
    have hh (z : DomainQuotient level D) : (jPlane hD).symm (invariant z) = z := (jPlane hD).symm_apply_apply _
    refine ⟨_,hf.comp_of_eq (analytic_coord hD L) (congrArg L.coord (hh y)),?_⟩
    simpa only [Function.comp_apply,hh] using he

include hD in
theorem regular_iff {A : Set (DomainQuotient level D)} {y : DomainQuotient level D}
    (hy : y ∈ A) (k : ℕ) :
    Regular A y k ↔ ComplexGerms.RegularAt (invariant '' A) (invariant y) k := by
  have h := (chart hD y).regular_iff (mem_univ y) hy k
  change _ ↔ ComplexGerms.RegularAt (invariant '' (A ∩ univ)) (invariant y) k at h
  rwa [inter_univ] at h

end
end ZilberPink.Legendre.ModularSquare
