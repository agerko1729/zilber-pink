import ZilberPink.YPBasis
import ZilberPink.YPUniversal
import ZilberPink.YXGroup

/-!
# The pointed path cover of an open plane domain

The cover and the group acting on it come from actual
paths. The group is Mathlib's fundamental group of the
domain at the specified base point.
-/

namespace ZilberPink.PathCover

open Set Energy.Hermitian

variable {U : Set ℂ} (ho : IsOpen U) (hc : PathConnectedSpace U) (z : U)

noncomputable def plane : FlatCover (FundamentalGroup U z) (Total z) where
  base := U
  open_base := ho
  proj := Total.proj
  cover := isCoveringMap (hasBasis_of_isOpen ho) z
  onto := by
    haveI := hc
    exact proj_surjective
  deck := deck
  continuous := continuous_deck
  preserves := fun _ _ => rfl
  transitive := deck_transitive

theorem plane_rightDeck : RightDeck (plane ho hc z) :=
  ⟨deck_one,deck_mul,deck_injective⟩

noncomputable def puncturedCover (P : Finset ℂ) (w : punctured P) :
    FlatCover (FundamentalGroup (punctured P) w) (Total w) :=
  plane (isOpen_punctured P) (pathConnected_punctured P) w

variable (P : Finset ℂ) (w : punctured P)

theorem punctured_rightDeck : RightDeck (puncturedCover P w) :=
  plane_rightDeck (isOpen_punctured P) (pathConnected_punctured P) w

theorem punctured_simplyConnected : SimplyConnectedSpace (Total w) :=
  simplyConnected (hasBasis_of_isOpen (isOpen_punctured P)) w

theorem punctured_monodromy (g : FundamentalGroup (punctured P) w) :
    ((puncturedCover P w).cover.monodromy g.toPath ⟨point w,rfl⟩).val =
      (puncturedCover P w).deck g (point w) :=
  monodromy_deck (puncturedCover P w).cover g

end ZilberPink.PathCover
