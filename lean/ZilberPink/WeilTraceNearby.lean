import ZilberPink.WeilEnergyBound
import ZilberPink.CharacterEnergyNear
import ZilberPink.CharacterIntegral

/-!
# Finitely many Hodge characters in nearby configurations

The marked curves and Hodge systems can vary simultaneously.
Small changes of the marked plane pull their characters back
to one uniformly bounded energy class.
-/

namespace ZilberPink.Energy.Characters

open Set PathCover Coordinates AffineLine
noncomputable section

theorem Change.card_eq {X Y : Plane} (e : Change X Y) : X.P.card = Y.P.card := by
  have he : e.map '' (X.P : Set ℂ)ᶜ = (Y.P : Set ℂ)ᶜ := e.image
  rw [image_compl_eq e.map.bijective] at he
  have hk : e.map '' (X.P : Set ℂ) = (Y.P : Set ℂ) := compl_injective he
  simpa only [hk,ncard_coe_finset] using (e.map.injective.injOn (s := (X.P : Set ℂ))).ncard_image.symm

namespace Plane

def nearHodge (X : Plane) (r : ℕ) : Set (X.G → ℤ) :=
  {χ | ∃ (Y : Plane) (ψ : Y.G → ℤ) (V : Variation (model Y.P) r), NearTrace X χ Y ψ ∧
    ∀ a, (V.loopMatrices (classicalLine Y.P) Y.w a).trace = (ψ a : ℂ)}

theorem mem_nearHodge (X : Plane) {r : ℕ} (V : Variation (model X.P) r) {χ : X.G → ℤ}
    (h : ∀ a, (V.loopMatrices (classicalLine X.P) X.w a).trace = (χ a : ℂ)) :
    χ ∈ X.nearHodge r :=
  ⟨X,χ,V,⟨Change.refl X,contDiff_id,contDiff_id,Change.small_refl X,by rw [Change.loops_refl]; rfl⟩,h⟩

theorem exists_nearHodge_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Plane) {χ : X.G → ℤ}, χ ∈ X.nearHodge r →
      ∃ ρ : X.G →* Mat r, Realizes χ ρ ∧ TraceOver X r χ ∧
        (Cut.wholeValues X.cover ρ).Nonempty ∧ Cut.wholeEnergy X.cover ρ ≤ C*(X.P.card:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := exists_wholeEnergy_bound r
  refine ⟨2*C,by positivity,?_⟩
  rintro X χ ⟨Y,_,V,⟨e,hf,hi,hd,rfl⟩,ht⟩
  let σ := V.loopMatrices (classicalLine Y.P) Y.w
  have hσ : Realizes (transfer e.loops χ) σ := ⟨semi_loops Y V,ht⟩
  let ρ := σ.comp e.loops.toMonoidHom
  have hρ := hσ.transport e.loops.symm
  change Realizes ((transfer e.loops).symm (transfer e.loops χ)) ρ at hρ
  rw [Equiv.symm_apply_apply] at hρ
  have htr := (TraceOver.transfer_iff e.loops χ).mpr (integral_character Y V hσ)
  let m := Cut.moveMarking X.cover e.map hf hi
  have he : ρ.comp e.loops.symm.toMonoidHom = σ :=
    MonoidHom.ext fun a => congrArg σ (e.loops.apply_symm_apply a)
  have hm : (Cut.wholeValues (Cut.moveCover X.cover e.map) ρ).Nonempty := by
    rw [e.wholeValues_moveCover,he]
    exact whole_energy_nonempty V Y.w
  have hb := m.bounded_of_near (δ := 1/16) (by norm_num) (fun z _ => hd.2 z)
  obtain ⟨hn,_,hl⟩ := m.symm.compare (show (0:ℝ) < 1+9*(1/16) by norm_num) (m.bounded_backward hb) hm
  refine ⟨ρ,hρ,htr,hn,?_⟩
  rw [e.wholeEnergy_moveCover,he] at hl
  change _ ≤ (1+9*(1/16))*AffineLine.wholeEnergy V Y.w at hl
  rw [e.card_eq]
  linarith only [hl,(h V Y.w).2.1,(h V Y.w).2.2]

theorem finite_nearHodge (X : Plane) (r : ℕ) : (X.nearHodge r).Finite := by
  obtain ⟨C,_,h⟩ := exists_nearHodge_bound r
  rcases X.P.eq_empty_or_nonempty with hp | hp
  · haveI : SimplyConnectedSpace (punctured X.P) := hp.symm ▸ simplyConnected_empty
    haveI : Subsingleton X.G := inferInstanceAs (Subsingleton (Path.Homotopic.Quotient X.w X.w))
    refine (finite_singleton (fun _ : X.G => (r:ℤ))).subset ?_
    intro χ hχ
    obtain ⟨ρ,hρ,_⟩ := h X hχ
    refine funext fun a => Int.cast_injective (α := ℂ) ?_
    rw [← hρ.tr,Subsingleton.elim a 1,map_one]
    simp
  obtain ⟨t,W⟩ := punctured_scale X.P X.w hp
  refine (W.finite_scalar_characters (r := r) (16*(C*(X.P.card:ℝ)^2))).subset ?_
  intro χ hχ
  obtain ⟨ρ,hρ,_,hn,he⟩ := h X hχ
  refine ⟨ρ,hρ.tr,(W.scalar_le ρ).trans ?_⟩
  unfold Cut.wholeEnergy at he
  linarith only [W.compact_le_whole hn,he]

end Plane
end
end ZilberPink.Energy.Characters
