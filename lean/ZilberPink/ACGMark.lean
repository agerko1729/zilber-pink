import ZilberPink.ACEIntrinsic
import ZilberPink.ACGLine
import ZilberPink.ACGLimit
import ZilberPink.RegularMaxima

/-!
# Arithmetic point tests near a generic marking
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (Z : Subvariety X)

theorem exists_regular_genericMark (hs : M.Smooth) :
    ∃ s : V.GenericMark z Z, ∃ d, Nonempty (M.LocalPlot (Z : Set X) s.x d) := by
  obtain ⟨E,hE,hn,hreg⟩ := M.generic_immersedPlot Z
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain ⟨y,hy,he,hg,_⟩ := V.exists_maxima_near hs hx (M.near_of_isOpen hE.isOpen_compl hx')
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point y) (M.point z)
  let s : V.GenericMark z Z := ⟨y,hy,hg,V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ⟩
  obtain ⟨P⟩ := hreg y hy he
  exact ⟨s,_,⟨P.toLocalPlot⟩⟩

namespace GenericMark

variable {V z Z} (s : V.GenericMark z Z) {G : Set (Mat r)} (D : LineDetector G)

def frameAt (y : X) : Mat r := s.e.l * V.H s.x y

theorem isHodgeAt_iff (y : X) (hy : y ∈ V.patch s.x) : D.IsHodge V.weight V.label (s.frameAt y) ↔
    V.markedGroup s.x y ⊆ s.e.act ⁻¹' G := by
  have hB := (V.polarized s.x y hy).of_rational_isometry (V.polarized z z (V.covers z)) s.e s.isometry
  have he : s.e.act '' V.markedGroup s.x y = pointGroup V.weight V.label (s.frameAt y) :=
    s.e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  rw [D.isHodge_iff (B := s.frameAt y) hB,← he,image_subset_iff]

def HodgeNearAlgebraic : Prop :=
  M.Near s.x (fun y => y ∈ (Z : Set X) → M.AlgebraicPoint y → y ∈ V.patch s.x ∧
    D.IsHodge V.weight V.label (s.frameAt y))

theorem isHodge_iff_near (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) {d : ℕ} (L : M.LocalPlot (Z : Set X) s.x d) :
    D.IsHodge V.weight V.label s.frame ↔ s.HodgeNearAlgebraic D := by
  change D.IsHodge V.weight V.label (s.frameAt s.x) ↔ _
  rw [s.isHodgeAt_iff D s.x (V.covers s.x)]
  constructor
  · intro h
    exact (V.near_markedGroup_of_max L (V.covers s.x) s.generic).mono fun y hy hz _ =>
      ⟨(hy hz).1,(s.isHodgeAt_iff D y (hy hz).1).mpr ((hy hz).2.trans h)⟩
  intro h
  apply V.markedGroup_le_of_algebraic hs hM (V.covers s.x) (s.e.rational_preimage D.rational) hZ s.mem
  exact ProjectiveModel.Near.mono h fun y hy hz ha =>
    ⟨(hy hz ha).1,(s.isHodgeAt_iff D y (hy hz ha).1).mp (hy hz ha).2⟩

end GenericMark
end
end ZilberPink.Coordinates.Variation
