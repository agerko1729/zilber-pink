import ZilberPink.PeriodSymmetrySelection

/-!
# Algebraicity of an arbitrary marking-invariant selection of integral isometries
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation Tensor Twist
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (A : Set (RationalChange r)) (hQ : ∀ i, V.Q i = Q)

def locus : Set X := {x | ∃ i, x ∈ V.patch i ∧ ∃ e ∈ A, Fixes V.label (V.H i x) e}

include hQ in
theorem isClosed_locus (h : (V.tensorVariation 2 1).HasBoundedComponents)
    (hn : Q.det ≠ 0) (hs : stable V A)
    (he : ∀ e ∈ A, e ∈ isometries Q ∧ e.integral) : IsClosed (locus V A) := by
  obtain ⟨K,hK⟩ := bounded_word hn
  have hh : locus V A = BoundedClass.x '' selection V A K := by
    ext x
    constructor
    · rintro ⟨i,hi,e,he',hf⟩
      obtain ⟨u,hu,hb,hd⟩ := hK e (he _ he').1 (he _ he').2
      have hB := V.polarized i x hi
      rw [hQ] at hB
      have hU := (hd _ _ _ hB).mpr hf
      have hS := supported_of_balanced hB.basis hU
      let p : (V.tensorVariation 2 1).BoundedClass K :=
        { x := x, chart := i, mem := hi, v := proj 2 1 V.weight u
          integral := fun t => hu (idx r 2 1 V.weight t)
          hodge := (balanced_iff_piece hB.basis hS).mp hU
          bound := by
            change (pairing (liftRep 2 1 V.weight (V.Q i)) _ _).re ≤ _
            rwa [pairing_proj _ hS,hQ] }
      refine ⟨p,⟨u,⟨hS,fun B hB hb => ?_⟩,rfl⟩,rfl⟩
      rw [hQ] at hB
      exact ⟨e,he',(hd _ _ _ hB).mp hb⟩
    rintro ⟨p,⟨u,hU,hu⟩,rfl⟩
    have hB := V.polarized _ _ p.mem
    refine ⟨p.chart,p.mem,hU.2 _ hB ((balanced_iff_piece hB.basis hU.1).mpr ?_)⟩
    rw [hu]
    exact p.hodge
  rw [hh]
  exact h.isClosed_image _ (selection_step V A hQ hs)
end
end ZilberPink.Coordinates.PeriodSymmetry
