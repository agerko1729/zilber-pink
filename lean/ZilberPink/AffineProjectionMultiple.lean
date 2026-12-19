import ZilberPink.AffineProjectionRefine
import ZilberPink.AffineRationalMultiple

/-!
# Arithmetic projections with prescribed smaller affine target
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CoverProjection

open MvPolynomial
variable {A : ModelObj} {d : ℕ} (G : A.M.CoverProjection d)

open Refinement
variable {q : PrimeChart.Pol d} (hq : q ≠ 0) (hd : G.p ∣ q)

def refineTo : A.M.CoverProjection d where
  U := Refinement.locus G q
  openU := open_locus G q
  nonempty := by
    obtain ⟨z,hz⟩ := AffinePrincipal.nonempty_part q hq
    let t := AffinePrincipal.back q ⟨z,hz⟩
    obtain ⟨y,hy⟩ := G.onto (target G hd t)
    exact ⟨_,(mem_locus G q y).mpr (hy.symm ▸ t.property)⟩
  p := q
  ne_zero := hq
  j := G.j
  coord_ne x hx := G.coord_ne x hx.1
  proj := Refinement.project G q
  cover := Refinement.cover G hd
  onto t := by
    obtain ⟨y,hy⟩ := G.onto (target G hd t)
    exact ⟨⟨y.val,(mem_locus G q y).mpr (hy.symm ▸ t.property)⟩,Subtype.ext (congrArg (fun a : AffinePrincipal.region G.p => a.val) hy)⟩
  finite t := by
    have hi : Injective (incl G q) := fun _ _ h => Subtype.ext (congrArg (fun x : G.region => x.val) h)
    refine ((G.finite (target G hd t)).preimage hi.injOn).subset fun x hx => ?_
    exact (commutes G hd x).trans (congrArg (target G hd) hx)
  equations := G.equations
  eval_proj y := G.eval_proj (incl G q y)
  relations := G.relations
  graph t v := by
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact (G.graph (target G hd t) v).mp ⟨incl G q x,(commutes G hd x).trans (congrArg _ hx),hx'⟩
    intro hv
    obtain ⟨y,hy,he⟩ := (G.graph (target G hd t) v).mpr hv
    exact ⟨⟨y.val,(mem_locus G q y).mpr (hy.symm ▸ t.property)⟩,Subtype.ext (congrArg (fun a : AffinePrincipal.region G.p => a.val) hy),he⟩
  monic i := by
    obtain ⟨b,hb,he⟩ := G.monic i
    exact ⟨b,hb,fun x => he (incl G q x)⟩
  local_form x := by
    obtain ⟨b,hb,he⟩ := G.local_form (incl G q x)
    exact ⟨b,hb,(incl G q).continuous.continuousAt.eventually he⟩

theorem arithmetic_refineTo {hA : A.M.StableOverAlgebraics} (hG : G.Arithmetic hA)
    (ha : PrimeChart.ArithmeticProjection.Algebraic q) : (G.refineTo hq hd).Arithmetic hA := by
  refine ⟨ha,hG.2.1,fun σ x hx => ⟨hG.2.2 σ x hx.1,fun hh => ?_⟩⟩
  obtain ⟨hj,he⟩ := hA.chart_act σ (G.coord_ne _ hx.1)
  have ht := hh hj
  change MvPolynomial.eval (A.M.chart G.j (hA.act σ x)) (bind₁ G.equations q) = 0 at ht
  rw [he,eval_arithmetic σ _ (Chow.algebraic_bind₁ ha hG.2.1),map_eq_zero] at ht
  exact hx.2 (fun _ => ht)

end ProjectiveModel.CoverProjection
end
end ZilberPink.Coordinates
