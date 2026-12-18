import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.NoetherianSpace
import ZilberPink.Base

/-!
# The Zariski topology of the coordinate base

The linear equations through a chosen representative cut out its singleton
on the base. Vanishing ideals reverse strict inclusion of closed subsets.
The Hilbert basis theorem therefore gives the descending chain condition
on closed subsets of the entire base. Neither argument needs smoothness,
irreducibility or a choice of local chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Proportionality to a representative is expressed by linear equations
using any one of its nonzero coordinates. -/
theorem t1 (M : ProjectiveModel X n) : T1Space X := by
  classical
  refine ⟨fun x => (M.closed_iff {x}).mpr ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  let C := {v : Vec n | ∀ i, v i * M.rep x j = v j * M.rep x i}
  let f (i : Fin n) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.X i * MvPolynomial.C (M.rep x j) -
      MvPolynomial.X j * MvPolynomial.C (M.rep x i)
  refine ⟨C, ⟨⟨Set.range f, ?_⟩, ?_⟩, ?_⟩
  · ext v
    simp only [C, Set.mem_setOf_eq, Set.forall_mem_range, f, map_sub, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  · intro v hv a _ i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hv i]
  · ext y
    constructor
    · rintro rfl i
      exact mul_comm _ _
    · intro hy
      let a := M.rep y j / M.rep x j
      have he : M.rep y = a • M.rep x := by
        funext i
        change M.rep y i = (M.rep y j / M.rep x j) * M.rep x i
        rw [div_mul_eq_mul_div, eq_div_iff hj]
        exact hy i
      have ha : a ≠ 0 := by
        intro h
        rw [h, zero_smul] at he
        exact M.nonzero y he
      exact M.injective y x a ha he

/-- Polynomials vanishing at all the chosen representatives of a subset. -/
noncomputable def vanishingIdeal (M : ProjectiveModel X n) (S : Set X) :
    Ideal (MvPolynomial (Fin n) ℂ) :=
  ⨅ x ∈ S, RingHom.ker (MvPolynomial.eval (M.rep x))

theorem mem_vanishingIdeal (M : ProjectiveModel X n) (S : Set X)
    (p : MvPolynomial (Fin n) ℂ) :
    p ∈ M.vanishingIdeal S ↔ ∀ x ∈ S, MvPolynomial.eval (M.rep x) p = 0 := by
  simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]

/-- The chosen representatives need no continuity property. The defining
equations of each closed set are among the polynomials in its ideal. -/
theorem vanishingIdeal_le_iff (M : ProjectiveModel X n) {S T : Set X} (hT : IsClosed T) :
    M.vanishingIdeal T ≤ M.vanishingIdeal S ↔ S ⊆ T := by
  constructor
  · intro h x hx
    obtain ⟨C, ⟨⟨F, heq⟩, _⟩, hC⟩ := (M.closed_iff T).mp hT
    rw [hC, heq]
    intro p hp
    have hpT : p ∈ M.vanishingIdeal T := by
      apply (M.mem_vanishingIdeal T p).mpr
      intro y hy
      rw [hC, heq] at hy
      exact hy p hp
    exact (M.mem_vanishingIdeal S p).mp (h hpT) x hx
  · intro h p hp
    exact (M.mem_vanishingIdeal S p).mpr fun x hx =>
      (M.mem_vanishingIdeal T p).mp hp x (h hx)

theorem noetherian (M : ProjectiveModel X n) : NoetherianSpace X := by
  haveI : WellFoundedGT (Ideal (MvPolynomial (Fin n) ℂ)) :=
    IsNoetherian.wellFoundedGT MvPolynomial.isNoetherianRing_fin
  have h : StrictAnti (fun S : Closeds X => M.vanishingIdeal (S : Set X)) := by
    intro S T hlt
    refine lt_iff_le_not_ge.mpr ⟨(M.vanishingIdeal_le_iff T.isClosed).mpr hlt.le, ?_⟩
    intro hle
    exact (not_le_of_gt hlt) ((M.vanishingIdeal_le_iff S.isClosed).mp hle)
  exact ((noetherianSpace_TFAE X).out 0 1).mpr h.wellFoundedLT

end ZilberPink.Coordinates.ProjectiveModel
