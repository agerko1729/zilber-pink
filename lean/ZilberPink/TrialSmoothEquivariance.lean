import ZilberPink.TrialSmoothSheet

/-!
# Equivariance of the mean without freeness of the deck action
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)

omit [Group F] in
theorem Good.transfer {n : ℕ} {p q : Ω} (h : Good X n p) (he : X.z q = X.z p) : Good X n q := by
  obtain ⟨L,hL,hl⟩ := h
  obtain ⟨a,ha⟩ := X.transitive p q (Subtype.ext he.symm)
  refine ⟨L.shift a,he.symm ▸ hL,?_⟩
  change X.deck a (L.lift (X.z q)) = q
  rwa [he,hl]

theorem mean_equivariant (a : F) (n : ℕ) (p : Ω) :
    mean H n (X.deck a p) = (ρ a)ᴴ * mean H n p * ρ a := by
  have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  by_cases h : Good X n p
  · obtain ⟨L,hL,hl⟩ := h
    have hh : (L.shift a).lift (X.z (X.deck a p)) = X.deck a p := by
      rw [he]
      exact congrArg (X.deck a) hl
    rw [mean_eq H (L.shift a) (he.symm ▸ hL) hh,mean_eq H L hL hl,he]
    let B : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap (pull (ρ a)).toLinearMap
    have ha : H.value ∘ (L.shift a).lift = B ∘ (H.value ∘ L.lift) := funext fun y => H.equivariant a _
    rw [ha]
    exact map_avg B (fun _ hy => (sheet_smooth H L (hL hy)).continuousAt)
  have h' : ¬ Good X n (X.deck a p) := fun hh => h (hh.transfer he.symm)
  simp only [mean,dif_neg h,dif_neg h',H.equivariant]

end
end ZilberPink.Energy.TrialSmooth
