import ZilberPink.StalkVariationRanks

/-!
# Independence of the monodromy and the generic group from splitting choices
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)

abbrev system : Variation M r := (D.charts h).variation

include h k in
theorem splitting_step (x : X) (p : ℤ) : step D.label (H x x) p = step D.label (K x x) p :=
  ((h x x (D.frames.covers _)).2 p).trans ((k x x (D.frames.covers _)).2 p).symm

theorem splitting_markedGroup (x : X) : (D.system h).markedGroup x x = (D.system k).markedGroup x x :=
  pointGroup_eq_of_pieces_eq _ _ _ _ _ ((h x x (D.frames.covers _)).1.piece_eq_of_step_eq
    (k x x (D.frames.covers _)).1 (D.splitting_step h k x))

theorem splitting_transport {x y : M.Points} (γ : Path x y) :
    (D.system h).transportChange γ = (D.system k).transportChange γ := rfl

theorem splitting_monodromy (z : X) : (D.system h).monodromyGroup z = (D.system k).monodromyGroup z := rfl

theorem splitting_genericGroup (z : X) : (D.system h).genericGroup z = (D.system k).genericGroup z := by
  unfold Variation.genericGroup
  simp only [D.splitting_transport h k,D.splitting_markedGroup h k]

theorem splitting_domain (z : X) : (D.system h).hodgeDomain z = (D.system k).hodgeDomain z := by
  unfold Variation.hodgeDomain genericDomain
  rw [D.splitting_genericGroup h k]
  have he (T : Mat r) (p : ℤ) : step D.label (T * H z z) p = step D.label (T * K z z) p :=
    (columnSpace_mul _ _ _).trans ((congrArg (T.mulVec '' ·) (D.splitting_step h k z p)).trans
      (columnSpace_mul _ _ _).symm)
  have hh (G : Set (Mat r)) : orbitFrames D.label G (H z z) = orbitFrames D.label G (K z z) := by
    simp only [orbitFrames,he]
  exact congrArg (Subtype.val ⁻¹' ·) (hh _)

end StalkVariation
end
end ZilberPink.Coordinates
