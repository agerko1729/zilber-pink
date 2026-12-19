import ZilberPink.AVSGeometric
import ZilberPink.ASSimple

/-!
# Continuity and dense comparison for the square

Density of integral monodromy in the geometric
action on the original space gives the same density
for the action on the Betti square.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K Γ : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g)) [N.Normal]

omit [CharZero K] in
theorem continuous_sandwichMatrix :
    Continuous (fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [sandwichMatrix, LinearMap.toMatrix'_apply, sandwichField_apply]
  exact (continuous_apply i).comp ((B.encodeField K).continuous_of_finiteDimensional.comp
    ((continuous_snd.mul continuous_const).mul continuous_fst))

omit [N.Normal] in
theorem continuous_squareAction [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : Continuous ρ) :
    Continuous (B.squareAction R hR σ he ρ hz) := by
  have h : ⇑(B.squareAction R hR σ he ρ hz) = fun g => B.sandwichMatrix K (ρ g.1⁻¹) (ρ g.2) :=
    funext (B.squareAction_eq R hR σ he ρ hz)
  rw [h]
  have ht : Continuous (fun g : Γ × Γ => (ρ g.1⁻¹, ρ g.2)) :=
    (hc.comp continuous_fst.inv).prodMk (hc.comp continuous_snd)
  have hcomp := (B.continuous_sandwichMatrix (K := K)).comp ht
  simpa only [Function.comp_def] using hcomp

theorem continuous_fiberAction [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : Continuous ρ) :
    Continuous (B.fiberAction R hR σ he ρ hz) :=
  (B.continuous_squareAction R hR σ he ρ hz hc).comp continuous_subtype_val

variable (hr : ∀ a : N, ρ a = σ a)
    (S : B.sub.variation.monodromyGroup ⟨z,z⟩ → Square ℤ B.s)
    (hS : ∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K)))

include hr hS hu in
theorem geometricAction_subset_closure :
    range (B.geometricAction R hR σ he ρ hz) ⊆ closure (range fun j => (S j).map (Int.castRingHom K)) := by
  rw [B.range_geometricAction R hR σ he ρ hz hr, ← B.range_sandwichMatrix K R hR S hS]
  refine (image_mono ?_).trans (image_closure_subset_closure_image B.continuous_sandwichMatrix)
  rw [closure_prod_eq]
  exact prod_mono hu hu

include hr hl hu in
theorem multiplicityFree_geometricAction : MultiplicityFree (matrixRep (B.geometricAction R hR σ he ρ hz)) := by
  obtain ⟨S,hS⟩ := B.sub.variation.exists_integral_monodromy_matrices ⟨z,z⟩
  exact B.multiplicityFree_field _ S hS (B.loops_subset_geometricAction R hR σ he ρ hz hr S hS hl)
    (B.geometricAction_subset_closure R hR σ he ρ hz hr S hS hu)

end ZilberPink.Coordinates.Variation.SquareSpan
