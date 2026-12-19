import ZilberPink.SpreadIsometry
import ZilberPink.DeckInduction
import ZilberPink.ACLFlag
import ZilberPink.AAGCurveBasepoint
import ZilberPink.MRMoving
import ZilberPink.MRTrace
import ZilberPink.TRArithmetic

/-!
# From horizontal flags to a comparison on the arithmetic total space

The loop representation on the distinguished summand
determines the required adjoint comparison. The other
summands can have different monodromies on the fiber.
-/

namespace ZilberPink.Coordinates

open Set Function Arithmetic
noncomputable section

def RationalChange.ofRepresentation {G : Type} [Group G] {r : ℕ} (ρ : G →* Square ℚ r)
    (g : G) : RationalChange r where
  l := (ρ g).map (algebraMap ℚ ℂ)
  v := (ρ g⁻¹).map (algebraMap ℚ ℂ)
  lv := by rw [← Matrix.map_mul,← map_mul,mul_inv_cancel,map_one]; simp
  vl := by rw [← Matrix.map_mul,← map_mul,inv_mul_cancel,map_one]; simp
  l_rat := fun i j => ⟨ρ g i j,rfl⟩
  v_rat := fun i j => ⟨ρ g⁻¹ i j,rfl⟩

namespace FaithfulSpread.MovingLift

variable {A : ModelObj} {z : A.X} {r : ℕ} {V : Variation A.M r} {E : V.MonodromySplit A.smooth z}
    {D : FaithfulSpread A z} (L : D.MovingLift E)

def HasFlags : Prop :=
  ∃ (a : Fin E.s → ℤ) (F : DeckFiltration D.S (D.i z) 0 a (E.moving.variation.Q z)),
    ∀ (g : L.H) x p, ((L.extension.matrixAction g).map (algebraMap ℚ ℂ)).mulVec ''
      step a (F.H (PathCover.deck g.val x)) p = step a (F.H x) p

theorem exists_inclusion (hf : L.HasFlags) :
    ∃ (W : WeightedVariation D.S.M 0) (T : Matrix (Fin W.r) (Fin E.s) ℂ),
      W.r = L.H.index * E.s ∧ Injective T.mulVec ∧ ∀ g : A.M.Loops z,
        (W.V.pullback D.regular_i).piMatrices (A.M.point z) g * T =
          T * E.moving.variation.piMatrices (A.M.point z) g := by
  letI := L.finite
  obtain ⟨a,F,hF⟩ := hf
  have ha : F.RationalAction L.extension.matrixAction := by
    intro g
    refine ⟨D.isometry_of_closure _ (L.geometric g),?_⟩
    intro x p
    exact (RationalChange.ofRepresentation _ g).piece_image_of_step (F.polarized _) (F.polarized _)
      (hF g x) p
  obtain ⟨W,T,hW,hT,h⟩ := F.exists_induced ha L.marking
  refine ⟨W,T,hW,hT,?_⟩
  intro g
  let v := D.splitExact.kernelEquiv g
  let u : D.geometric.subgroupOf L.H := ⟨⟨v.val,L.contains v.property⟩,v.property⟩
  have ht := h u.val
  rw [L.extension.matrixAction_restricts] at ht
  change W.V.piMatrices (D.S.M.point (D.i z)) (D.toPointedSpread.fiberLoops g) * T =
    T * (D.rational E.moving.variation (D.splitExact.kernelEquiv g)).map (algebraMap ℚ ℂ) at ht
  rw [D.rational_loop] at ht
  rw [W.V.piMatrices_pullback D.regular_i]
  exact ht

theorem exists_comparison (hf : L.HasFlags) :
    ∃ W : WeightedVariation D.S.M 0, W.r = L.H.index * E.s ∧
      (W.V.pullback D.regular_i).LocalHodgeRepresentation E.moving.variation := by
  obtain ⟨W,T,hr,hi,h⟩ := L.exists_inclusion hf
  obtain ⟨J,hJ⟩ := (W.V.pullback D.regular_i).exists_loopMap_of_injective E.moving.variation z T hi
    (fun γ => h (.fromPath (Path.Homotopic.Quotient.mk γ)))
  exact ⟨W,hr,E.representation_of_loopMap hJ W.weight⟩

theorem finiteOptima (hf : L.HasFlags)
    (ha : ∀ W : WeightedVariation D.S.M 0, W.r = L.H.index * E.s → D.S.ArithmeticJointFinite W) :
    V.FiniteOptima := by
  obtain ⟨W,hr,h⟩ := L.exists_comparison hf
  exact E.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint D.S W E.moving.weighted
    E.fixed.weighted D.regular_i D.stableS h E.zero (ha W hr))

end FaithfulSpread.MovingLift
end
end ZilberPink.Coordinates
