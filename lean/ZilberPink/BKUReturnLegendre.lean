import ZilberPink.BKUReturnPointPowers

/-!
# Adjoining a single external Legendre factor

Converting each summand to its endomorphisms and adding one
independent Legendre slot gives a single system whose ordinary
powers support all the elliptic detectors.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation MovingField Legendre.Factors
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (L : List (WeightedVariation B.M w))

def withLegendre : WeightedVariation (B.product line).M 0 :=
  (pullback (B.M.regular_snd line.M) ellipticEnd).plus (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))

theorem withLegendre_section : HasLegendre (B := B.product line)
    (B.M.stableOverAlgebraics_segre line.M hb stable_line) (withLegendre L) := by
  let z := Classical.arbitrary B.X
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero z)
  obtain ⟨x,_,_,_,hx⟩ := hb.exists_algebraicPoint_in_chart B.M.definedOverAlgebraics_univ (mem_univ z) hj Filter.univ_mem
  let f := B.M.regular_mk_left line.M x
  refine ⟨_,f,?_,?_⟩
  · intro σ y
    have hh : (⟨x,stable_line.act σ y⟩ : B.M.Product line.M) = ⟨hb.act σ x, stable_line.act σ y⟩ :=
      ProjectiveModel.Product.ext (hb.act_of_algebraicPoint σ hx).symm rfl
    exact hh.trans (B.M.act_segre line.M hb stable_line σ ⟨x,y⟩).symm
  exact (left (B := B.product line) (pullback (B.M.regular_snd line.M) ellipticEnd)
    (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))).pullback f

theorem withLegendre_separated (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) :
    Separated (B := B.product line) (B.M.stableOverAlgebraics_segre line.M hb stable_line) (withLegendre L) := by
  let A := B.product line
  let ha : A.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre line.M hb stable_line
  let p := B.M.regular_fst line.M
  let q := B.M.regular_snd line.M
  have he : Origin ha (pullback q ellipticEnd) :=
    elliptic_origin.pull q (fun σ x => congrArg ProjectiveModel.Product.snd (B.M.act_segre line.M hb stable_line σ x))
  apply Separated.plus_origin he
  change Separated ha (pullback p (sum (L.map adjoint)))
  rw [pullback_sum]
  apply Separated.of_small
  intro T hT
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
  have ho : p.imageClosure (whole A.X) = whole B.X := p.imageClosure_whole
    (show Function.Surjective (fun x : A.X => x.fst) from fun x => ⟨⟨x,Classical.arbitrary _⟩,rfl⟩).denseRange
  rcases hL V hV with h | h
  · left
    change (V.V.endomorphisms.pullback p).data.a (whole A.X) ≤ 1
    rwa [(V.V.endomorphisms.pullback_ranks p B.smooth _).2,ho,V.V.endomorphisms_orbit]
  right
  change (V.V.endomorphisms.pullback p).data.p (whole A.X) = 0
  rwa [V.V.endomorphisms.pullback_period p B.smooth,ho,V.V.endomorphisms_period]

include hb in
theorem withLegendre_iff_pointPowers (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) :
    (B.product line).ArithmeticJointFinite (withLegendre L) ↔ PointPowers (withLegendre L) :=
  (withLegendre_separated hb L hL).iff_pointPowers (withLegendre_section hb L)

end
end ZilberPink.Coordinates.RankOneProducts
