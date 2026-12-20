import ZilberPink.BKUFieldLift
import ZilberPink.ProjectiveDensity
import ZilberPink.SPModelObj

/-!
# Lifting a nearby projective conjugate

A prescribed conjugate sufficiently close to the first point can be
realized by an automorphism keeping the second point in any specified
classical neighborhood. Apply the affine lift to two tuples of ratios.
-/

namespace ZilberPink.Coordinates.AnchorSpread

open Set Filter
open scoped Topology

theorem lift_projective {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (hb : M.StableOverAlgebraics) (ha : N.StableOverAlgebraics) (t : T)
    {x : X} {H : X → Prop} (h : M.Near x H) :
    N.Near t (fun y => (∃ σ, ha.act σ t = y) → ∃ σ, ha.act σ t = y ∧ H (hb.act σ x)) := by
  obtain ⟨i,hi,U,hU,hu⟩ := h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (N.nonzero t)
  let w := N.chart j t
  let v := M.chart i x
  let f := fun z : Vec (m+n) => z ∘ Fin.natAdd m
  have hf : Continuous f := continuous_pi fun k => continuous_apply (Fin.natAdd m k)
  have he : f (Fin.append w v) = v := funext fun k => Fin.append_right _ _ k
  change U ∈ 𝓝 v at hU
  have hl := Specialization.conjugate_append_near w v
    ((hf.tendsto (Fin.append w v)) (he.symm ▸ hU))
  refine ⟨j,hj,_,hl,?_⟩
  rintro y hy h'y ⟨τ,hτ⟩
  obtain ⟨σ,hσ,hs⟩ := h'y ⟨τ,hτ ▸ (ha.chart_act τ hj).2⟩
  obtain ⟨ht,ht'⟩ := ha.chart_act σ hj
  obtain ⟨hx,hx'⟩ := hb.chart_act σ hi
  refine ⟨σ,N.eq_of_chart_eq ht hy (ht'.trans hσ.symm),hu _ hx ?_⟩
  change σ ∘ f (Fin.append w v) ∈ U at hs
  rw [he] at hs
  rwa [hx']

theorem lift_near {B A : ModelObj} (hb : B.M.StableOverAlgebraics) (ha : A.M.StableOverAlgebraics)
    (t : A.X) {x : B.X} {H : B.X → Prop} (h : B.M.Near x H) :
    A.M.Near t (fun y => (∃ σ, ha.act σ t = y) → ∃ σ, ha.act σ t = y ∧ H (hb.act σ x)) :=
  lift_projective hb ha t h

end ZilberPink.Coordinates.AnchorSpread
