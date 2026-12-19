import Mathlib.Analysis.Calculus.Deriv.Prod
import ZilberPink.ARGenericLift
import ZilberPink.OrbitRank

/-!
# Hodge-compatible regular homomorphisms

Under a regular homomorphism carrying the parametrized Hodge
operators to those of a second splitting, the complex point
group maps onto the second point group. The derivative at
identity carries the first Lie space onto the second.
-/

namespace ZilberPink.Coordinates.RegularHom

open Filter Set MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}

private theorem mem_lie_iff_arc (A : Mat r) :
    A ∈ lie G ↔ ∃ f : ℂ → Mat r, f 0 = 1 ∧ (∀ᶠ z in 𝓝 0, f z ∈ G) ∧
      AnalyticAt ℂ f 0 ∧ HasDerivAt f A 0 := by
  constructor
  · rintro ⟨f, h₀, hm, hf⟩
    refine ⟨f, h₀, hm, ?_, ?_⟩
    · exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hf i j).1
    change HasDerivAt (fun z i j => f z i j) (fun i j => A i j) 0
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (hf i j).2]
    exact (hf i j).1.differentiableAt.hasDerivAt
  rintro ⟨f, h₀, hm, ha, hd⟩
  change AnalyticAt ℂ (fun z i j => f z i j) 0 at ha
  change HasDerivAt (fun z i j => f z i j) (fun i j => A i j) 0 at hd
  exact ⟨f, h₀, hm, fun i j => ⟨analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j,
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).deriv⟩⟩

theorem maps_lie_of_mapsTo (h : RegularHom G F) (hm : MapsTo F G H) :
    MapsTo (fderiv ℂ F 1) (lie G) (lie H) := by
  intro X hX
  obtain ⟨f, h₀, hg, ha, hd⟩ := (mem_lie_iff_arc X).mp hX
  have hF : AnalyticAt ℂ F 1 := h.analyticAt (by simp)
  have hF' : HasFDerivAt F (fderiv ℂ F 1) (f 0) := by rw [h₀]; exact hF.differentiableAt.hasFDerivAt
  exact (mem_lie_iff_arc _).mpr ⟨F ∘ f, by rw [Function.comp_apply, h₀, h.one],
    hg.mono (fun _ h' => hm h'), hF.comp_of_eq ha h₀, hF'.comp_hasDerivAt 0 hd⟩

theorem surjOn_lie_of_local_lift (h : RegularHom G F) {L : Mat s → Mat r}
    (hL : AnalyticAt ℂ L 1) (h₀ : L 1 = 1)
    (he : ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B) :
    SurjOn (fderiv ℂ F 1) (lie G) (lie H) := by
  intro X hX
  obtain ⟨f, hf₀, hm, ha, hd⟩ := (mem_lie_iff_arc X).mp hX
  have ht : Tendsto f (𝓝 0) (𝓝 1) := by simpa only [hf₀] using ha.continuousAt.tendsto
  let g := L ∘ f
  have hg : AnalyticAt ℂ g 0 := hL.comp_of_eq ha hf₀
  have hg₀ : g 0 = 1 := by simp only [g, Function.comp_apply, hf₀, h₀]
  have h' : ∀ᶠ t in 𝓝 0, g t ∈ G ∧ F (g t) = f t := hm.mp (ht.eventually he)
  have hY := hg.differentiableAt.hasDerivAt
  refine ⟨deriv g 0, (mem_lie_iff_arc _).mpr ⟨g, hg₀, h'.mono (fun _ h => h.1), hg, hY⟩, ?_⟩
  have hF : HasFDerivAt F (fderiv ℂ F 1) (g 0) := by
    rw [hg₀]
    exact (h.analyticAt (by simp)).differentiableAt.hasFDerivAt
  have heq : f =ᶠ[𝓝 0] F ∘ g := h'.mono fun _ h => h.2.symm
  exact ((hF.comp_hasDerivAt 0 hY).congr_of_eventuallyEq heq).unique hd

theorem map_lieSpace_of_dense (h : RegularHom G F) (hG : RationalGroup G) (hp : (vanishing G).IsPrime)
    (hH : RationalGroup H) (hm : MapsTo F G H) (hd : H ⊆ affine (F '' G)) :
    (lieSpace hG).map (fderiv ℂ F 1).toLinearMap = lieSpace hH := by
  obtain ⟨_, hL, h₀, he⟩ := h.exists_local_lift hG hp hH hm hd
  exact SetLike.coe_injective (Subset.antisymm (image_subset_iff.mpr (h.maps_lie_of_mapsTo hm))
    (h.surjOn_lie_of_local_lift hL h₀ he))

variable {w w' : ℤ} {a : Fin r → ℤ} {B : Mat r} {b : Fin s → ℤ} {C : Mat s}
    (h : RegularHom (pointGroup w a B) F) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (ht : ∀ z : ℂ, z ≠ 0 → F (torusOperator w a B z) = torusOperator w' b C z)
include h hB hC ht

theorem maps_pointGroup : MapsTo F (pointGroup w a B) (pointGroup w' b C) := by
  have hg := h.rational_preimage (rational_pointGroup w a B hB) (rational_pointGroup w' b C hC)
  intro T hT
  refine (hT _ hg fun U hU => ⟨torus_le_pointGroup _ _ _ hU, ?_⟩).2
  obtain ⟨z, hz, he⟩ := hU
  rw [(torusOperator_iff w a B hB z U).mpr he, ht z hz]
  exact torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hC hz)

theorem pointGroup_le_affine_image :
    pointGroup w' b C ⊆ affine (F '' pointGroup w a B) := by
  have hg := h.rational_image_closure (rational_pointGroup w a B hB)
  have hs : hodgeTorus w' b C ⊆ {T | T.det ≠ 0 ∧ T ∈ affine (F '' pointGroup w a B)} := by
    intro T hT
    refine ⟨torus_invertible w' b C hC hT, subset_affine _ ?_⟩
    obtain ⟨z, hz, he⟩ := hT
    exact ⟨torusOperator w a B z, torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB hz),
      (ht z hz).trans ((torusOperator_iff w' b C hC z T).mpr he).symm⟩
  exact fun _ hT => (pointGroup_le w' b C hg hs hT).2

theorem exists_pointGroup_lift :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ T in 𝓝 1, T ∈ pointGroup w' b C → L T ∈ pointGroup w a B ∧ F (L T) = T :=
  h.exists_local_lift (rational_pointGroup w a B hB) (prime_pointGroup w a hB)
    (rational_pointGroup w' b C hC) (h.maps_pointGroup hB hC ht) (h.pointGroup_le_affine_image hB hC ht)

theorem image_pointGroup : F '' pointGroup w a B = pointGroup w' b C := by
  obtain ⟨_, _, _, he⟩ := h.exists_pointGroup_lift hB hC ht
  exact Subset.antisymm (image_subset_iff.mpr (h.maps_pointGroup hB hC ht))
    (h.surjOn_of_local_lift (rational_pointGroup w a B hB) (rational_pointGroup w' b C hC)
      (isConnected_pointGroup w' b hC).isPreconnected he)

theorem map_lieSpace :
    (lieSpace (rational_pointGroup w a B hB)).map (fderiv ℂ F 1).toLinearMap =
      lieSpace (rational_pointGroup w' b C hC) :=
  h.map_lieSpace_of_dense (rational_pointGroup w a B hB) (prime_pointGroup w a hB)
    (rational_pointGroup w' b C hC) (h.maps_pointGroup hB hC ht) (h.pointGroup_le_affine_image hB hC ht)

end ZilberPink.Coordinates.RegularHom
