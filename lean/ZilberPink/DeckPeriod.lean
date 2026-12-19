import ZilberPink.DeckVariation
import ZilberPink.ACBFlat

/-!
# Equivariant flags on the based path cover of a variation

Reverse parallel transport gives the filtration in a
fixed fiber. This construction and descent by local
sections identify the integral representations admitting
a variation with prescribed polarization and labels.
-/

namespace ZilberPink.Coordinates.Variation

open PathCover Set Filter Function Arithmetic
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

def deckFiltration : DeckFiltration A z V.weight V.label (V.Q z) where
  H x := (V.backChange x).l * V.H (A.M.value x.proj) (A.M.value x.proj)
  polarized x := by
    obtain ⟨γ,hγ⟩ := V.backChange_reached x
    rw [← hγ]
    exact V.polarized_in_marking γ (V.covers _)
  horizontal f g hf hg he := by
    have ht := hg.eventually (V.backChange_near (g 0))
    simp only [he,A.M.value_point] at ht
    obtain ⟨F,hF⟩ := V.transversality (f 0) _ f hf (ht.mono fun _ hh => hh.choose)
    refine ⟨_,hF.of_change (V.backChange (g 0)).l (V.backChange (g 0)).det_left_ne_zero ?_⟩
    filter_upwards [ht] with t hh p
    obtain ⟨hy,he'⟩ := hh
    simp only [comp_apply,he,A.M.value_point,he',RationalChange.mul_l,mul_assoc]
    rw [← V.transition_step hy (V.covers _) p]
    unfold step
    rw [columnSpace_mul,columnSpace_mul]

theorem deckFiltration_action : (V.deckFiltration z).IntegralAction (V.integerPiMatrices z) := by
  intro g
  rw [V.integerPiMatrices_cast]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  refine ⟨V.transportChange_isometry γ,fun x p => ?_⟩
  let y := A.M.value x.proj
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have ht : V.transportChange γ * V.backChange (deck g x) = V.backChange x := by
    change V.transportChange γ *
      (V.arcChange _ ((Path.Homotopic.Quotient.mk γ).trans x.path))⁻¹ = _
    rw [V.arcChange_trans,V.arcChange_mk,mul_inv_rev]
    have he : γ.map (Homeomorph.refl A.M.Points).continuous = γ := by ext; rfl
    rw [he]
    exact mul_inv_cancel_left (V.transportChange γ) (V.backChange x)
  change (V.transportChange γ).l.mulVec '' piece V.label ((V.backChange (deck g x)).l * V.H y y) p =
    piece V.label ((V.backChange x).l * V.H y y) p
  unfold piece
  rw [← columnSpace_mul,← mul_assoc,← RationalChange.mul_l,ht]

theorem exists_deckFiltration_iff {w : ℤ} {a : Fin r → ℤ} {Q : Square ℚ r}
    (ρ : A.M.Loops z →* Square ℤ r) :
    (∃ F : DeckFiltration A z w a Q, F.IntegralAction ρ) ↔
      ∃ U : Variation A.M r, U.weight = w ∧ U.label = a ∧ U.Q z = Q ∧ U.integerPiMatrices z = ρ := by
  constructor
  · rintro ⟨D,h⟩
    letI := A.M.pathConnected_points
    obtain ⟨S⟩ := exists_deckSections (A.M.point z) (TraceBound.base_hasBasis A.smooth)
    exact ⟨D.variation ρ h S,rfl,rfl,rfl,D.integerPi_eq ρ h S⟩
  rintro ⟨U,rfl,rfl,rfl,rfl⟩
  exact ⟨U.deckFiltration z,U.deckFiltration_action z⟩

end
end ZilberPink.Coordinates.Variation
