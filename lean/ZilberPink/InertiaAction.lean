import ZilberPink.RiemannArithmeticRealize
import ZilberPink.RiemannModelExistence

/-!
# Realizing a finite permutation action by a coordinate cover
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Energy.Characters

namespace Action

variable {P : Finset ℂ} {z : punctured P} {H L : Type} [Group H] [MulAction H L]

local instance : PathConnectedSpace (punctured P) := pathConnected_punctured P

private abbrev hb (P : Finset ℂ) := hasBasis_of_isOpen (isOpen_punctured P)

variable (ρ : Loops z →* H)

private abbrev D := NormalCover.sheets ρ (hb P)

private theorem act_tr (x y) (hy : y ∈ (D ρ).patch x) (u : H) :
    (D ρ).tr x y hy u = (D ρ).tr x y hy 1 * u := by
  change _ * u = (_ * 1) * u
  rw [mul_one]

def cover : Energy.Characters.Sheets (punctured P) (fun _ => L) where
  patch := (D ρ).patch
  mem := (D ρ).mem
  opened := (D ρ).opened
  tr x y hy := MulAction.toPerm ((D ρ).tr x y hy 1)
  self x a := by
    change (D ρ).tr x x _ 1 • a = a
    rw [(D ρ).self,one_smul]
  agree x y hy := by
    filter_upwards [(D ρ).agree x y hy] with w hw h k a
    change (D ρ).tr x w h 1 • a = (D ρ).tr y w k 1 • ((D ρ).tr x y hy 1 • a)
    rw [hw h k 1,act_tr ρ y w, mul_smul]

def move (u : L) (y : (D ρ).Total) : (cover (L := L) ρ).Total := ⟨y.proj,y.label • u⟩

theorem continuous_move (u : L) : Continuous (move ρ u) := by
  refine continuous_def.mpr fun S hS y hy => ?_
  filter_upwards [hS (move ρ u y) hy] with w hw h
  change Energy.Characters.Sheets.Total.mk w ((D ρ).tr _ w h y.label • u) ∈ S
  rw [act_tr,mul_smul]
  exact hw h

def label (u : L) : (cover (L := L) ρ).Total := move ρ u (NormalCover.origin ρ (hb P))

private theorem initial : (NormalCover.origin ρ (hb P)).label = 1 := NormalCover.along_refl ρ

theorem label_eq (u : L) : label ρ u = ⟨z,u⟩ := by
  change (⟨z,(NormalCover.origin ρ (hb P)).label • u⟩ : (cover (L := L) ρ).Total) = _
  rw [initial,one_smul]

theorem endpoint (a : Loops z) (u : L) :
    ((cover ρ).covering.monodromy a.toPath ⟨label ρ u,rfl⟩).val =
      label ρ (((ρ (.fromPath (NormalCover.start z z)))⁻¹ * ρ a *
        ρ (.fromPath (NormalCover.start z z))) • u) := by
  have he := monodromy_natural (D ρ).covering (cover ρ).covering
    (continuous_move ρ u) (fun _ => rfl) a.toPath ⟨NormalCover.origin ρ (hb P),rfl⟩
  rw [NormalCover.endpoint] at he
  rw [label_eq ρ (_ • u)]
  exact he.symm

end Action

end
end ZilberPink.RiemannCover.Inertia
