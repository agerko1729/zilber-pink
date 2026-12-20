import ZilberPink.GradingProjectorBound
import ZilberPink.GradingProjectorMarkCert

/-!
# Finitely many optima give a uniform denominator for all strict point drops
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}

open PointExcess
variable {arith : Prop} {k : ℤ}

theorem uniform_of_optima (S : Set (Subvariety B.X)) (hs : S ⊆ inside (Y : Set B.X))
    (hf : (optima V.data.e S).Finite) :
    ∃ N : ℕ, ∀ x, point x ∈ S → Cert V x N (V.pointOrbitRank x + sdim Y) := by
  choose M hM using uniform_cert V
  obtain ⟨N,hN⟩ := (hf.image M).bddAbove
  refine ⟨N,fun x hx => ?_⟩
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨Z,hZ,hxZ,he⟩ := exists_optimal_above sdim V.data.e S (sdim Y)
    (fun _ h => hm.monotone (hs h)) (fun _ _ _ _ h => hm h) hx
  have ht := hm.monotone (hs hZ.1)
  rw [V.source_defect_point,Variation.source_defect_sdim] at he
  exact (hM Z x (hxZ rfl)).mono (hN ⟨Z,hZ,rfl⟩) (by omega)

theorem bound_of_optima (S : Set (Subvariety B.X)) (hs : S ⊆ inside (Y : Set B.X))
    (hf : (optima V.data.e S).Finite) (hk : 0 < k)
    (hp : ∀ x ∈ drops arith V Y k, point x ∈ S) : Bound V Y (drops arith V Y k) := by
  obtain ⟨N,hN⟩ := uniform_of_optima S hs hf
  refine ⟨N,fun x hx => (hN x (hp x hx)).mono le_rfl ?_⟩
  have h := hx.2.2
  rw [Variation.source_defect_sdim] at h
  omega

theorem bound_of_finite (hf : V.FiniteOptima) (Y : Subvariety B.X) (hk : 0 < k) :
    Bound V Y (drops arith V Y k) :=
  bound_of_optima _ Subset.rfl (hf _ Y.isClosed) hk (fun _ hx => singleton_subset_iff.mpr hx.1)

theorem bound_of_arithmetic (hf : CMSweep.ArithmeticCompetitors V) (Y : Subvariety B.X) (hk : 0 < k) :
    Bound V Y (drops True V Y k) :=
  bound_of_optima (CMSweep.arithmeticInside B Y) (fun _ h => h.1) (hf _ Y.isClosed) hk
    (fun _ hx => ⟨singleton_subset_iff.mpr hx.1,hx.2.1 trivial⟩)

theorem analytic_iff_denominators {f : ℕ → ℕ} (hf : SmallOnRays f) :
    AnalyticZilberPink ↔ ComplexDenominators f := by
  refine ⟨?_,analytic_of_denominators hf⟩
  intro h _ _ _ M W _ _ _ _
  have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  exact bound_of_finite ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima M W.V) _ (by unfold threshold;omega)

end
end ZilberPink.Coordinates.GradingProjector
