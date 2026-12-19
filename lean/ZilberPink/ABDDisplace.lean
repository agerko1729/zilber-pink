import ZilberPink.ABDRelations
import ZilberPink.ABDWitness

/-!
# Lifting a sequence on one arithmetic envelope

A single diagonal scale forces ordinary specialization at
the varying sites. The arithmetic envelope is fixed so its
equations also cut out the displaced base components.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Specialization
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    {I : Ultrafilter ℕ} {Y : Subvariety X} {y : ℕ → X}

local notation "ν" => n+r*r

def SpecializedAt (Y : Subvariety X) (p z : Vec ν) : Prop :=
  V.SpecializingLift Y D.i D.marking p z (L.g (L.q (FrameTuple.base n r z)))

theorem exists_specializingLift_scale (hI : (I : Filter ℕ) ≤ atTop) (hM : M.StableOverAlgebraics)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hj : ∀ a, M.rep (y a) L.j ≠ 0) (hY : ∀ a, M.arithmeticClosure {y a} = (Y : Set X))
    {U : ℕ → Set (Vec ν)} (hU : ∀ a, U a ∈ 𝓝 (D.graph (y a))) :
    ∃ u, Tendsto u (I : Filter ℕ) atTop ∧ ∀ g : ℝ, 0 ≤ g → D.HasDisplacedLie I u g y →
      ∀ᶠ a in (I : Filter ℕ), ∃ z ∈ U a, D.SpecializedAt Y (D.graph (y a)) z := by
  let p := D.graph ∘ y
  obtain ⟨u,hu,hd⟩ := exists_specialization_scale hI p hU
  refine ⟨u,hu,fun g hg hl => ?_⟩
  obtain ⟨v,hv,he,hgap,N,B,hB⟩ := hl
  let z := D.lift ∘ v
  let t := L.g ∘ L.q ∘ v
  let j : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  have hp : Tendsto p (I : Filter ℕ) (𝓝 (D.graph x)) := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have hm (i) := Sampling.moderate_of_limit ⟨hg,hu⟩ (tendsto_pi_nhds.mp hp i)
  have hsp := hd g hg hm z he hgap N
  have hz : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) := tendsto_of_negligible_coords ⟨hg,hu⟩ hp he
  have hb (a) : z a ∘ j = v a := FrameTuple.base_pack _ _
  have hb' (a) : p a ∘ j = M.chart L.j (y a) := FrameTuple.base_pack _ _
  have ht : Tendsto v (I : Filter ℕ) (𝓝 (M.chart L.j x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := tendsto_pi_nhds.mp hz (j i)
    have he' : D.graph x ∘ j = M.chart L.j x := FrameTuple.base_pack _ _
    change Tendsto (fun a => (z a ∘ j) i) _ (𝓝 ((D.graph x ∘ j) i)) at ht
    simpa only [hb,he'] using ht
  have hq : Tendsto (L.q ∘ v) (I : Filter ℕ) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto.comp ht
  have hcoords : ∀ᶠ a in (I : Filter ℕ), M.rep (t a) L.j ≠ 0 ∧ M.chart L.j (t a) = z a ∘ j :=
    ((hq.eventually L.chart).and hv).mono fun a h => ⟨h.1,h.2.trans (hb a).symm⟩
  have hs := ProjectiveModel.baseSamples_of_gap j hgap hcoords
  have hy' : ∀ᶠ a in (I : Filter ℕ), t a ∈ (Y : Set X) := by
    filter_upwards [hsp,hcoords] with a ha hc
    have h := ha.2.self_of_nhds
    rw [(N.chart a).center] at h
    rw [← hY a]
    apply (M.mem_arithmeticClosure_iff_chart (hj a) hc.1).mpr
    rw [← hb' a,hc.2]
    intro q hq
    have hh := h (MvPolynomial.rename j q)
    rw [MvPolynomial.eval₂_rename,MvPolynomial.eval₂_rename] at hh
    exact hh hq
  have hdef : Chow.DefinedOverAlgebraics M.chow (Y : Set X) := (hY 0) ▸ hM.arithmeticClosure_defined _
  filter_upwards [hsp,hB,hq.eventually D.eventually_shift,B.inside_of_defined hs hu hdef hy',
    (B.small hs hu hM).2,B.immersedPlot hs hu hM,N.system.zero] with a ha hB hD hle hdef hP h₀
  obtain ⟨P⟩ := hP
  refine ⟨z a,ha.1,?_⟩
  unfold SpecializedAt
  rw [show FrameTuple.base n r (z a) = v a from hb a]
  have hi : D.marking (z a) = 1 := by
    simp only [marking,z,Function.comp_apply,lift,FrameTuple.base_pack,FrameTuple.matrix_pack]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD.invertible)
  refine ⟨hi,hD.mem,B.Y a,hle,hdef,⟨_,⟨P.toLocalPlot⟩⟩,_,(N.chart a).c,
    (N.chart a).analytic,(N.chart a).center,ha.2,fun T hT => ?_⟩
  obtain ⟨w,hw,he⟩ := hB hT
  have hh := ((N.chart a).tangent_iff h₀ w).mpr ((PrimeChart.mem_zariskiTangent _ _ _).mp hw)
  obtain ⟨b,hb⟩ := ((N.chart a).tangent w).mpr hh
  exact ⟨b,(congrArg (derivativeAt D.marking (z a)) hb).trans he⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
