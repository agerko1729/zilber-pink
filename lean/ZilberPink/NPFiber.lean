import ZilberPink.PointPathLift
import ZilberPink.SimpleFiber

/-!
# Local analytic sections of a finite projection

On a principal open all coordinate roots are simple.
A nearby lift of the whole point identifies the tuple
of implicit coordinate roots as a genuine section.
-/

namespace ZilberPink.PrimeChart

open Coordinates Set Filter
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]

def projectionFiber (t : Vec d) : Set (Vec n) := {x | ∃ g : Coord P →ₐ[ℂ] ℂ, Above g t ∧ g ∘ coords P = x}

variable [Algebra.IsIntegral (Pol d) (Coord P)]

theorem finite_projectionFiber (t : Vec d) : (projectionFiber P t).Finite := by
  classical
  let f := fun i => minpoly (Pol d) (coords P i)
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (coords P i))
  let K := fun i => ((f i).map (MvPolynomial.eval t)).roots.toFinset
  apply (Set.Finite.pi' (fun i => (K i).finite_toSet)).subset
  rintro _ ⟨g, hg, rfl⟩ i
  have hr := hg.root (coords P i)
  rw [Polynomial.eval₂_eq_eval_map] at hr
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((hm i).map _).ne_zero).mpr hr)

variable [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]

theorem nonempty_projectionFiber (t : Vec d) : (projectionFiber P t).Nonempty := by
  obtain ⟨g, hg⟩ := lift_point (B := Coord P) (FaithfulSMul.algebraMap_injective (Pol d) (Coord P))
    (MvPolynomial.aeval t)
  exact ⟨_, g, hg, rfl⟩

theorem exists_projection_test {p : Pol n} (hp : p ∉ P.asIdeal) :
    ∃ Q : Pol d, Q ≠ 0 ∧ ∀ (t : Vec d), MvPolynomial.eval t Q ≠ 0 → ∀ x ∈ projectionFiber P t,
      x ∈ locus P ∧ MvPolynomial.eval x p ≠ 0 ∧ ∃ a : Vec d → Vec n,
        AnalyticAt ℂ a t ∧ a t = x ∧ ∀ᶠ v in 𝓝 t, a v ∈ projectionFiber P v := by
  have hn : coordMap P p ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨q, hq, hq'⟩ := exists_base_test (d := d) hn
  choose r hr hr' using fun i => exists_simple_test (d := d) (coords P i)
  refine ⟨q * ∏ i, r i, mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun i _ => hr i), ?_⟩
  rintro t ht _ ⟨g, hg, rfl⟩
  simp only [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at ht
  refine ⟨mem_locus_coords P g, by rw [eval_coordMap]; exact hq' _ g hg ht.1, ?_⟩
  obtain ⟨a, ha, he, U, hU, hl⟩ := exists_analytic_tuple (fun i => hg.root (coords P i))
    (fun i => hr' i t _ (ht.2 i) (hg.root _))
  refine ⟨a, ha, he, ?_⟩
  filter_upwards [hl, hg.near_lift (coords P) hU] with v hv hk
  obtain ⟨k, hk, hu⟩ := hk
  exact ⟨k, hk, (hv _ hu).mp (fun i => hk.root _)⟩

end ZilberPink.PrimeChart
