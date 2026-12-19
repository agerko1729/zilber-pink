import ZilberPink.LocalInertiaTransport
import ZilberPink.CrossingGeometry

/-!
# Finite local monodromy over a neighborhood of a period

The entire group of local loop actions at a given basepoint
is contained in a finite group. Transport to the fixed
marking identifies it with a subgroup of a flag stabilizer.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set PolarizedQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hs hQ hI in
theorem finite_monodromy_near_period (b : PolarizedQuotient V.weight V.label (V.Q z) Γ) :
    ∃ W ∈ 𝓝 b, ∀ y : X, V.polarizedPeriodMap hΓ (M.point y) ∈ W →
      ∃ K : Subgroup (RationalChange r), Finite K ∧ ∀ γ : Path (M.point y) (M.point y),
        (∀ t, V.polarizedPeriodMap hΓ (γ t) ∈ W) → V.transportChange γ ∈ K := by
  letI := M.pathConnected_points
  obtain ⟨C,rfl⟩ := Quotient.exists_rep b
  obtain ⟨F⟩ := FlagWindow.exists_window C
  refine ⟨F.region Γ,F.region_mem hQ,fun y hy => ?_⟩
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [← V.mk_transportedFrame η hΓ] at hy
  obtain ⟨e,he,hfit⟩ := F.exists_admits hy
  let f := MulAut.conj (e * V.transportChange η)
  let S := flagStabilizer Γ C
  let K := S.comap f.toMonoidHom
  letI : Finite S := finite_flagStabilizer hQ hI C
  have hK : Finite K := Finite.of_injective (fun a : K => (⟨f a.val,a.property⟩ : S))
    (fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)))
  exact ⟨K,hK,fun γ hγ => V.conjugate_mem_flagStabilizer η hΓ hs hQ hI F γ hγ he hfit⟩

end ZilberPink.Coordinates.Variation
