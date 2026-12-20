import ZilberPink.SpinJointLie
import ZilberPink.MatchingLieCentral
import ZilberPink.FFAxes
import ZilberPink.AffineLine

/-! Equal orbit rank makes the joint Lie algebra a graph over the left block. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

open HodgeSum
variable {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {B C : Mat 3}
variable (hB : Polarized 0 a Q B) (hC : Polarized 0 b S C)

abbrev mark : AffineLine.Space ∅ := AffineLine.of 0 (by simp)
abbrev system := constantVariation (AffineLine.model ∅) 0 a Q B hB
abbrev axis := (system hB).rightAxis (system hC) rfl mark

theorem mem_axis (T : Mat 3) : T ∈ axis hB hC ↔ block 0 T ∈ L (hB.block hC) :=
  (system hB).mem_rightAxis (system hC) rfl mark T

theorem axis_le : axis hB hC ≤ L hC := (system hB).rightAxis_le (system hC) rfl mark

theorem increment : rank (hB.block hC) - rank hB =
    Filtered.rank (parabolicSpace b C) (axis hB hC) :=
  (system hB).directSum_point_increment (system hC) rfl mark

theorem bounds : rank hB ≤ rank (hB.block hC) ∧ rank (hB.block hC) ≤ rank hB + rank hC := by
  have hi := increment hB hC
  have ha := Filtered.rank_nonneg (parabolicSpace b C) (axis hB hC)
  have hb : Filtered.rank (parabolicSpace b C) (axis hB hC) ≤ rank hC :=
    Filtered.rank_mono _ (axis_le hB hC)
  omega

theorem block_rational {T U : Mat 3} (h : block T U ∈ L (hB.block hC)) (σ : ℂ ≃+* ℂ) :
    block (T.map σ) (U.map σ) ∈ L (hB.block hC) := by
  have hh := (rational_pointGroup 0 _ _ (hB.block hC).basis).map_mem_lie σ h
  rw [show (block T U).map σ = block (T.map σ) (U.map σ) from block_map _ _ σ.toRingHom] at hh
  exact hh

theorem axis_zero (hc : rank hC = 1) (he : rank (hB.block hC) = rank hB) : axis hB hC = ⊥ := by
  have hR : RationalSpace (axis hB hC) := by
    intro σ T hT
    apply (mem_axis hB hC _).mpr
    have hh := block_rational hB hC ((mem_axis hB hC _).mp hT) σ
    rwa [show (0:Mat 3).map σ = 0 by ext;simp] at hh
  have hp : axis hB hC ≤ parabolicSpace b C := by
    have hh := increment hB hC
    rw [he,sub_self,Filtered.rank] at hh
    apply inf_eq_left.mp
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    omega
  apply bot_unique
  intro T hT
  exact central_zero hC hc (axis_le hB hC hT) (fun _ hu => hR.commute_point_lie hC hp hT hu)

theorem projections : (L (hB.block hC)).map (projLeft 3 3).l = L hB ∧
    (L (hB.block hC)).map (projRight 3 3).l = L hC := by
  let V := system hB
  let W := system hC
  let U := V.directSum W rfl
  have hl : U.ChartQuotient V mark mark (projLeft 3 3) mark :=
    ⟨U.covers _,V.covers _,V.directSum_compatible_left W rfl (U.covers _)⟩
  have hr : U.ChartQuotient W mark mark (projRight 3 3) mark :=
    ⟨U.covers _,W.covers _,V.directSum_compatible_right W rfl (U.covers _)⟩
  obtain ⟨_,_,h₁,_⟩ := hl.projection rfl
  obtain ⟨_,_,h₂,_⟩ := hr.projection rfl
  exact ⟨h₁,h₂⟩

theorem block_mem {T U : Mat 3} (h : block T U ∈ L (hB.block hC)) : T ∈ L hB ∧ U ∈ L hC := by
  rw [←(projections hB hC).1,←(projections hB hC).2]
  exact ⟨⟨_,h,(projLeft 3 3).l_eq (project_left T U)⟩,⟨_,h,(projRight 3 3).l_eq (project_right T U)⟩⟩

theorem exists_right {T : Mat 3} (h : T ∈ L hB) : ∃ U, block T U ∈ L (hB.block hC) := by
  rw [←(projections hB hC).1] at h
  obtain ⟨X,hX,rfl⟩ := h
  exact ⟨_,((system hB).directSum_lie_block (system hC) rfl mark hX) ▸ hX⟩

theorem exists_left {U : Mat 3} (h : U ∈ L hC) : ∃ T, block T U ∈ L (hB.block hC) := by
  rw [←(projections hB hC).2] at h
  obtain ⟨X,hX,rfl⟩ := h
  exact ⟨_,((system hB).directSum_lie_block (system hC) rfl mark hX) ▸ hX⟩

theorem unique_right (he : axis hB hC = ⊥) {T U U' : Mat 3} (h : block T U ∈ L (hB.block hC))
    (h' : block T U' ∈ L (hB.block hC)) : U = U' := by
  have hm := (L (hB.block hC)).sub_mem h h'
  rw [block_sub,sub_self,←mem_axis hB hC,he] at hm
  exact sub_eq_zero.mp hm

end
end ZilberPink.Fuchsian.SpinSquare.Joint
