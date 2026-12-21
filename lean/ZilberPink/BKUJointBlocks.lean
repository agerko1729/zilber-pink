import ZilberPink.BKUJointProject
import ZilberPink.BKUJointFiltered

/-!
# Projecting commuting directions of a sum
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

def Blocks (G : Submodule ℂ (Mat (r+s))) : Prop :=
  ∀ X ∈ G, X = block (L X) (R X)

theorem generic_blocks : Blocks (lieSpace ((U).rational_genericGroup B.smooth x)) := by
  intro X hX
  obtain ⟨A,D,rfl⟩ := V.directSum_generic_lie_block W hw x B.smooth hX
  rw [(projLeft r s).l_eq (project_left _ _), (projRight r s).l_eq (project_right _ _)]

variable {G : Submodule ℂ (Mat (r+s))}

theorem block_rank_bounds (hb : Blocks G) :
    Filtered.rank F₁ (G.map L) ≤ Filtered.rank F G ∧
      Filtered.rank F G ≤ Filtered.rank F₁ (G.map L) + Filtered.rank F₂ (G.map R) := by
  apply rank_bounds
  intro X hX
  conv_lhs => rw [hb X hX]
  exact block_mem_parabolic _ _ _ _ _ _

theorem commute_blocks {X T : Mat (r+s)} (hx : X = block (L X) (R X)) (ht : T = block (L T) (R T))
    (h : Commute T X) : Commute (L T) (L X) ∧ Commute (R T) (R X) := by
  have he : block (L T * L X) (R T * R X) = block (L X * L T) (R X * R T) := by
    rw [←block_mul,←block_mul,←hx,←ht,h.eq]
  have h₁ := congrArg L he
  have h₂ := congrArg R he
  rw [(projLeft r s).l_eq (project_left _ _),(projLeft r s).l_eq (project_left _ _)] at h₁
  rw [(projRight r s).l_eq (project_right _ _),(projRight r s).l_eq (project_right _ _)] at h₂
  exact ⟨h₁,h₂⟩

theorem centralizer_maps (hb : Blocks G) (hn : N ≤ G) :
    (G ⊓ C).map L ≤ G.map L ⊓ V.monodromyCentralizer x ∧
      (G ⊓ C).map R ≤ G.map R ⊓ W.monodromyCentralizer x := by
  obtain ⟨hl,hr⟩ := V.monodromy_projections W x hw
  constructor
  · rintro _ ⟨X,⟨hX,hc⟩,rfl⟩
    refine ⟨Submodule.mem_map_of_mem hX,fun T ht => ?_⟩
    obtain ⟨A,hA,rfl⟩ := hl.ge ht
    exact (commute_blocks (hb X hX) (hb _ (hn hA)) (hc _ hA)).1
  rintro _ ⟨X,⟨hX,hc⟩,rfl⟩
  refine ⟨Submodule.mem_map_of_mem hX,fun T ht => ?_⟩
  obtain ⟨A,hA,rfl⟩ := hr.ge ht
  exact (commute_blocks (hb X hX) (hb _ (hn hA)) (hc _ hA)).2

end
end ZilberPink.Coordinates.JointCentralizer
