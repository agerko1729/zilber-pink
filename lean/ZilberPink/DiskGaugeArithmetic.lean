import ZilberPink.DiskGaugeFinite
import ZilberPink.PlaneBracketBounded
import ZilberPink.PlaneConjugateEnds

/-!
# Arithmetic descent in a rigid moving system by finitely many jet equations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

open AffineLine PlaneVariation PlaneFlag

def BoundedFrame (P : Finset ℂ) (A : Data r) :=
  Fits P (fun _ => 1) (operationBound r P.card + 1) A

theorem fits_simple {N : Option (Fin r) → PolMat r} {k : ℕ} (hd : ∀ i, DegreeLE (N i) k)
    (he : ∀ i t, t ∉ P → evaluate (N i) t = poles P t • A i t) :
    Fits P (fun _ => 1) (k+1) A := by
  refine ⟨fun s => (N s.1 s.2.1 s.2.2.1).coeff s.2.2.2.val,fun i t ht => ?_⟩
  ext j l
  have hv := congrFun (congrFun (he i t ht) j) l
  change (N i j l).eval t = poles P t * A i t j l at hv
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd i j l)),← Fin.sum_univ_eq_sum_range] at hv
  simp only [family,pow_one]
  exact (eq_div_iff ((poles_ne_zero P t).mpr ht)).mpr ((mul_comm ..).trans hv.symm)

variable {n : ℕ} {V : Variation (model P) n} {w : Space P} {D : V.MonodromySplit (smooth P) w}
    {U : Data D.s} {b : Fin D.s → ℤ}

theorem exists_bounded (D : V.MonodromySplit (smooth P) w) :
    ∃ U, Presents D D.moving.variation.label U ∧ BoundedFrame P U := by
  obtain ⟨A,N,h,hd,he⟩ := exists_bounded_presentation D
  exact ⟨A,h,fits_simple hd he⟩

theorem Presents.local_arithmetic_iff (h : Presents D b U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : x ∉ P) (hr : RigidAt b U x) :
    (∃ T, Presents D b T ∧ Defined P T) ↔ ∀ σ, ∃ M, Germ b U (act U σ) x M := by
  rw [h.exists_iff_model,arithmeticModel_iff_invariant hp h.1]
  obtain ⟨hu,hl,H,_⟩ := h
  exact forall_congr' fun σ => rigid_local_iff hu (fun i => (hu i).conjugated hp σ)
    hl (H.conjugate_logarithmicEnds hl hp σ) hx hr

theorem uniform_arithmetic_test (D : V.MonodromySplit (smooth P) w) (b : Fin D.s → ℤ)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : x ∉ P) :
    ∃ T, ∀ U, Presents D b U → BoundedFrame P U → RigidAt b U x →
      ((∃ W, Presents D b W ∧ Defined P W) ↔ ∀ σ, JetTest b U (act U σ) x T) := by
  obtain ⟨T,hT⟩ := finite_jet_iff b hx (fun _ => 1) (operationBound D.s P.card+1)
  refine ⟨T,fun U h hb hr => (h.local_arithmetic_iff hp hx hr).trans (forall_congr' fun σ => ?_)⟩
  exact (hT U _ hb (Fits.acted hb hp σ)).symm

end FilteredLine
end
end ZilberPink.Fuchsian
