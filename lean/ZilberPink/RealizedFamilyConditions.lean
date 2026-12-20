import ZilberPink.RealizedFamilyLeaf

/-!
# A joint Betti level and uniform conditions on its nearby fibers
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

structure HodgeChart (C : Specialization.Chart p n) (W : Slots d l → Ring h) (Q B : FamilyMatrix h r)
    (v : Vec h → Fin l → ℂ) (e : ℕ) (V : Variation (AffineLine.model P) r) (x : punctured P)
    (N : Mat r) (S : Set (Path x x)) [Fintype S] : Prop where
  regular : C.Regular
  mark : N.det ≠ 0
  marking : Saturated (markingSlots h r) p
  poles : ∀ i, RegularOverAlgebraics C.g (fun t => v (source C t) i)
  central : punctures (v ∘ source C) 0 = P
  realized : ∃ R : Realization V ((family C W v x.val N).coeff 0),
    R.C (AffineLine.of x.val x.property) x.val = (family C W v x.val N).L 0 ∧
      FlatForm.Adapted R (fun z => flags C B (0,z))
  level : BettiLevel S C W Q e V N 0
  separation : ObservedSeparation S C (basis W) (gramData (atMark W Q e x.val))
  nearby : ∀ᶠ t in 𝓝 0, OnProfile (active C (basis W)) (v ∘ source C) t ∧
    MovingTests (punctures (v ∘ source C) t) x S ∧ data C W Q B v V.label V.weight e t

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.regular_family : ∀ᶠ t in 𝓝 0, (family C W v x.val N).Regular t := by
  have hv : AnalyticAt ℂ (v ∘ source C) 0 := analyticAt_pi_iff.mpr fun i => (H.poles i).analyticAt C.analytic
  filter_upwards [(active_analytic C W).eventually_analyticAt,hv.eventually_analyticAt,
    eventually_eventually_nhds.mpr H.nearby] with t ht hv hp
  exact family_regular ht hv.continuousAt H.mark (hp.mono fun _ h => h.1) hp.self_of_nhds.2.1.mark

include H in
theorem HodgeChart.polar :
    ∀ z, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) 0 z := by
  obtain ⟨R,he,hR⟩ := H.realized
  intro z M hM
  change Reach (punctured (punctures (v ∘ source C) 0)) ((family C W v x.val N).coeff 0) x.val
    ((family C W v x.val N).L 0) z M at hM
  rw [H.central,← he] at hM
  exact central_polar hR hM.choose_spec.choose (H.nearby.self_of_nhds.2.2.basis z) hM

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
