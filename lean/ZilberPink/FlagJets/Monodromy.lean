import ZilberPink.BKUJointProject
import ZilberPink.PointBounds.Monodromy
import ZilberPink.ZFFreeze

/-!
# Recovering monodromy from a variation with one frozen fiber

Consider the kernel of projection of the joint generic Lie algebra
onto the constant copy. In the moving copy, the derived algebra of
this kernel is the Lie algebra of algebraic monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum Set Transvection
noncomputable section
variable {r : ℕ} {B : ModelObj} (V : Variation B.M r) (x : B.X)

local notation "G" => lieSpace (V.rational_genericGroup B.smooth x)
local notation "H" => lieSpace (V.rational_algebraicMonodromy x)

/-- Pairs of generic Lie directions equal modulo monodromy. -/
private def congruentBlocks : Submodule ℂ (Mat (r+r)) :=
  ((G).comap (LinearMap.fst ℂ _ _) ⊓
    (H).comap (LinearMap.snd ℂ _ _ - LinearMap.fst ℂ _ _)).map (blocks r r)

private theorem congruent_iff (X Y : Mat r) :
    block X Y ∈ V.congruentBlocks (B := B) x ↔ X ∈ G ∧ Y - X ∈ H := by
  refine ⟨?_, fun h => ⟨(X, Y), h, rfl⟩⟩
  rintro ⟨u, hu, he⟩
  have eq : u = (X, Y) := injective_blocks he
  rwa [eq] at hu

private theorem congruent_rational : RationalSpace (V.congruentBlocks (B := B) x) := by
  rintro σ _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
  change (block X Y).map σ.toRingHom ∈ _
  rw [block_map, V.congruent_iff]
  refine ⟨(V.rational_genericGroup B.smooth x).map_mem_lie σ hX, ?_⟩
  have h := (V.rational_algebraicMonodromy x).map_mem_lie σ (show Y - X ∈ H from hY)
  rwa [Matrix.map_sub _ σ.map_sub] at h

private theorem congruent_closed : GradingLie.Closed (V.congruentBlocks (B := B) x) := by
  rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩ _ ⟨⟨S, T⟩, ⟨hS, hT⟩, rfl⟩
  change block X Y * block S T - block S T * block X Y ∈ _
  rw [block_mul, block_mul, block_sub, V.congruent_iff]
  refine ⟨(V.rational_genericGroup B.smooth x).commutator_mem_lie hX hS, ?_⟩
  have hy : Y ∈ G := by
    rw [← sub_add_cancel Y X]
    exact (G).add_mem (V.lie_algebraicMonodromy_le B.smooth x hY) hX
  have hi := (V.monodromy_ideal B.smooth x).2.1
  have he : Y*T - T*Y - (X*S - S*X) =
      (Y*(T-S) - (T-S)*Y) - (S*(Y-X) - (Y-X)*S) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  exact (H).sub_mem (hi Y hy (T-S) hT) (hi S hS (Y-X) hY)

private theorem frozen_normalizes :
    (V.frozenPair x).genericGroup x ⊆ normalizer (V.congruentBlocks (B := B) x) := by
  let W := V.frozenPair x
  obtain ⟨y, hy, hi, he⟩ := (W.exists_genericGroup_near B.smooth (V.near_moving_loss (B := B) x)).2
  have hb := (V.polarized x x (V.covers x)).basis
  have hd := (V.polarized x y hi.2).basis
  have hg : grade V.weight V.label (V.H x x) ∈ G :=
    lieSpace_mono (V.markedGroup_rational (V.covers x)) (V.rational_genericGroup B.smooth x)
      (pointGroup_le _ _ _ (V.rational_genericGroup B.smooth x) (V.torus_subset_genericGroup x)) (grade_mem_lie _ _ _ hb)
  change W.genericGroup x ⊆ _
  rw [← he]
  apply GradingLie.point_normalizes (W.polarized x y hi).basis
    (V.congruent_rational x) (V.congruent_closed x)
  change grade V.weight (Fin.append V.label V.label) (block (V.H x x) (V.H x y)) ∈ _
  rw [Legendre.CM.grade_block _ _ _ hb hd, V.congruent_iff]
  exact ⟨hg, hy.1⟩

/-- The generic Lie algebra of the frozen pair recovers the full
monodromy Lie algebra, including all compact factors. -/
theorem monodromy_eq_frozen_brackets :
    H = Submodule.span ℂ {Z | ∃ X Y : Mat r,
      block (0 : Mat r) X ∈ lie ((V.frozenPair x).genericGroup x) ∧
      block (0 : Mat r) Y ∈ lie ((V.frozenPair x).genericGroup x) ∧ Z = X*Y - Y*X} := by
  let C := V.pullback (B.M.regular_const B.M x)
  let W := V.frozenPair x
  have hm : MapsTo (block (0 : Mat r)) (lie (V.algebraicMonodromy x)) (lie (W.genericGroup x)) :=
    fun _ ht => W.lie_algebraicMonodromy_le B.smooth x
      (directSum_monodromy_block (V := V) C rfl x (V.freeze_transport x x) ht)
  apply le_antisymm
  · rw [← (V.monodromy_ideal B.smooth x).2.2]
    refine Submodule.span_mono ?_
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact ⟨X, Y, hm hX, hm hY, rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨X, Y, hX, hY, rfl⟩
  have hg : Y ∈ G := by
    rw [← (C.generic_projections (B := B) V x rfl).2]
    exact ⟨_, hY, (projRight r r).l_eq (project_right _ _)⟩
  have hdiag := (V.congruent_iff x Y Y).mpr ⟨hg, by simp⟩
  have h := commutator_mem_of_normalizes (V.frozen_normalizes (B := B) x) hX hdiag
  rw [block_mul, block_mul, block_sub, V.congruent_iff, zero_mul, mul_zero, sub_self, sub_zero] at h
  exact h.2

theorem monodromy_eq_of_frozenPair {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (y : A.X)
    (he : ((V.frozenPair (f y)).pullback hf).genericGroup y = (V.frozenPair (f y)).genericGroup (f y)) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy y) =
      lieSpace (V.rational_algebraicMonodromy (f y)) := by
  change ((V.pullback hf).frozenPair y).genericGroup y = _ at he
  rw [(V.pullback hf).monodromy_eq_frozen_brackets (B := A) y,
    V.monodromy_eq_frozen_brackets (B := B) (f y), he]

end
end ZilberPink.Coordinates.Variation
