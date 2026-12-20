import ZilberPink.SpinFieldLocal
import ZilberPink.SpinFieldVelocity

/-!
# The global canonical correction of an arithmetic equation is horizontal
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable {δ : ArithmeticDerivation} {j : Fin 3}

theorem horizontal_correction (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    (hj : V.label j = 1) (ha : ArithmeticRegular P A) (hr : Regular P A)
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (h : FlatForm.Adapted C (fun _ => 1)) (δ : ArithmeticDerivation) :
    ∃ B, Horizontal P A A B ∧ ∀ t ∉ P, ∀ G, Canonical C j δ G t →
      (∀ᶠ u in 𝓝 t, SolvesAt A (arithVel δ A) G u) → B t = setTrace 0 (G t) := by
  have he (t : ℂ) (ht : t ∉ P) :
      ∀ᶠ z in 𝓝[≠] t, ∃ F, Canonical C j δ F z ∧ ∀ᶠ u in 𝓝 z, SolvesAt A (arithVel δ A) F u :=
    (active_near h hw hs hj hp (AffineLine.of t ht)).mono fun _ hu => exists_canonical hw hp hr hu δ
  have hv (t : ℂ) (ht : t ∉ P) := arithmetic_velocity δ ha hr hP ht
  have hb (t : ℂ) (ht : t ∉ P) : HasDerivAt (fun _ : ℂ => (0:ℂ)) (arithVel δ A t).trace t := by
    rw [hv t ht,trace_zero]
    exact hasDerivAt_const _ _
  obtain ⟨T,hT,hG⟩ := glue (Canonical C j δ) (fun _ _ _ h' => h'.near) he
    (fun _ _ _ _ h' k hf hg => h'.unique k hf hg) (fun _ ht => C.analytic_connection ht)
    (fun _ ht => arithVel_analytic δ hr ht) hb
  refine ⟨T,fun t ht => ?_,hG⟩
  simpa only [SolvesAt,hv t ht,add_zero] using hT t ht

end
end ZilberPink.Fuchsian.SpinSquare.PointField
