import ZilberPink.BKUAnchorCentralizerBound
import ZilberPink.BKUJointBlocks
import ZilberPink.BKUAnchorCentralizerIdentity
import ZilberPink.BKUFiberBranchMoving

/-!
# The commuting directions of a sum after removing the monodromy ranks
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s)
    (hw : V.weight = W.weight) (x : B.X)

local notation "U" => V.directSum W hw
local notation "N" => lieSpace (Variation.rational_algebraicMonodromy U x)
local notation "C" => Variation.monodromyCentralizer U x
local notation "L" => MTQuotient.l (projLeft r s)
local notation "R" => MTQuotient.l (projRight r s)
local notation "F" => parabolicSpace (Variation.label U) (Variation.H U x x)
local notation "F₁" => parabolicSpace V.label (V.H x x)
local notation "F₂" => parabolicSpace W.label (W.H x x)

theorem bound_factor {K : Submodule ℂ (Mat r)} (h : lieSpace (V.rational_algebraicMonodromy x) ≤ K) :
    Filtered.rank F₁ (K ⊓ V.monodromyCentralizer x) ≤ Filtered.rank F₁ K - V.monodromyOrbitRank x := by
  have he := V.rank_monodromy_sup_centralizer x K
  dsimp only at he
  have hh := Filtered.rank_mono F₁ (sup_le h (show K ⊓ V.monodromyCentralizer x ≤ K from inf_le_left))
  rw [he] at hh
  unfold Variation.monodromyOrbitRank
  omega

theorem upper {G : Submodule ℂ (Mat (r+s))} (hb : Blocks G) (hn : N ≤ G) :
    Filtered.rank F (G ⊓ C) ≤ Filtered.rank F₁ (G.map L) - V.monodromyOrbitRank x +
      (Filtered.rank F₂ (G.map R) - W.monodromyOrbitRank x) := by
  obtain ⟨hl,hr⟩ := V.monodromy_projections W x hw
  obtain ⟨h₁,h₂⟩ := centralizer_maps V W hw x hb hn
  have h₃ := (block_rank_bounds V W hw x (G := G ⊓ C) (fun _ ht => hb _ ht.1)).2
  refine h₃.trans (add_le_add ((Filtered.rank_mono F₁ h₁).trans (bound_factor V x ?_))
    ((Filtered.rank_mono F₂ h₂).trans (bound_factor W x ?_)))
  · rw [← hl]
    exact Submodule.map_mono hn
  rw [← hr]
  exact Submodule.map_mono hn

theorem lower :
    V.data.a (whole B.X) - V.monodromyOrbitRank x ≤
      Filtered.rank F (lieSpace ((U).rational_genericGroup B.smooth x) ⊓ C) := by
  let G := lieSpace ((U).rational_genericGroup B.smooth x)
  have he : G.map L = (N).map L ⊔ (G ⊓ C).map L := by
    rw [←Submodule.map_sup,←(U).generic_lie_eq_monodromy_sup_centralizer x]
  have ht : Filtered.rank F₁ (G.map L) ≤ Filtered.rank F₁ ((N).map L) + Filtered.rank F (G ⊓ C) := by
    rw [he]
    exact (Filtered.rank_sup_le ..).trans (add_le_add_right
      (block_rank_bounds V W hw x (G := G ⊓ C) (fun _ ht => generic_blocks V W hw x _ ht.1)).1 _)
  have hl : G.map L = _ := (V.generic_projections W x hw).1
  rw [hl,(V.monodromy_projections W x hw).1,←V.domain_eq_generic_rank x] at ht
  change V.data.a (whole B.X) ≤ V.monodromyOrbitRank x + Filtered.rank F (G ⊓ C) at ht
  exact sub_le_iff_le_add'.mpr ht

end
end ZilberPink.Coordinates.JointCentralizer
