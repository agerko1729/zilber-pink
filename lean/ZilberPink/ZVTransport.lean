import ZilberPink.ZVPaths
import ZilberPink.ZVCongr
import ZilberPink.ZVMoveCover
import ZilberPink.YPPlane

/-!
# Transport of representations between punctured planes

The geometric map of the base induces the isomorphism
of the fundamental groups. Replacing the transported
projection by the path cover preserves every energy.
-/

namespace ZilberPink.PathCover

open Energy.Hermitian Energy.Cut Set

noncomputable section

variable {P Q : Finset ℂ} (e : ℂ ≃ₜ ℂ) (h : e '' punctured P = punctured Q) (w : punctured P)

def planeEquiv : punctured P ≃ₜ punctured Q :=
  (e.image (punctured P)).trans (Homeomorph.setCongr h)

def planeLoops : FundamentalGroup (punctured P) w ≃* FundamentalGroup (punctured Q) (planeEquiv e h w) :=
  loopEquiv (hasBasis_of_isOpen (isOpen_punctured P)) (hasBasis_of_isOpen (isOpen_punctured Q))
    (planeEquiv e h) w

variable {r : ℕ} (ρ : FundamentalGroup (punctured P) w →* Mat r)

def moveRep : FundamentalGroup (punctured Q) (planeEquiv e h w) →* Mat r :=
  ρ.comp (planeLoops e h w).symm.toMonoidHom

theorem moveRep_map (g : FundamentalGroup (punctured P) w) :
    moveRep e h w ρ (FundamentalGroup.map ⟨planeEquiv e h,(planeEquiv e h).continuous⟩ w g) = ρ g := by
  exact congrArg ρ ((planeLoops e h w).symm_apply_apply g)

theorem wholeValues_moveRep :
    wholeValues (moveCover (puncturedCover P w) e) ρ =
      wholeValues (puncturedCover Q (planeEquiv e h w)) (moveRep e h w ρ) := by
  let k := planeEquiv e h
  obtain ⟨f,hf⟩ := exists_pathHomeomorph (hasBasis_of_isOpen (isOpen_punctured P))
    (hasBasis_of_isOpen (isOpen_punctured Q)) k w
  refine wholeValues_congr h f (planeLoops e h w) ?_ ?_ (moveRep_map e h w ρ)
  · intro p
    rw [hf]
    rfl
  · intro a p
    rw [hf]
    exact imagePath_deck ⟨k,k.continuous⟩ a p

theorem wholeEnergy_moveRep :
    wholeEnergy (moveCover (puncturedCover P w) e) ρ =
      wholeEnergy (puncturedCover Q (planeEquiv e h w)) (moveRep e h w ρ) :=
  congrArg sInf (wholeValues_moveRep e h w ρ)

end
end ZilberPink.PathCover
