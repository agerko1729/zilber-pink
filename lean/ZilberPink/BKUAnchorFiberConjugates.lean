import ZilberPink.BKUAnchorFiberEnvelope
import ZilberPink.BKUAnchorFiberFamily

/-!
# Conjugates of a weak optimum over its points

For every point of a weak optimum inside its own envelope,
the field automorphisms fixing the point produce only finitely
many distinct images of the optimum. For a fixed optimum,
one bound works even on conjugates through arbitrary points.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj JointGrowth ProjectiveModel
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ} (W : WeightedVariation B.M w)
    {Y : Subvariety B.X}

theorem ArithmeticRelation.act_component {F : B.X → Set B.X} (h : ArithmeticRelation (B := B) F)
    {x : B.X} (hY : Y ∈ maximalMembers (inside (F x))) (σ : ArithmeticAut) :
    subvarietyAction (hb.act σ) Y ∈ maximalMembers (inside (F (hb.act σ x))) := by
  let g := subvarietyAction (hb.act σ)
  have he (T : Subvariety B.X) : g T ∈ inside (F (hb.act σ x)) ↔ T ∈ inside (F x) := by
    change hb.act σ '' (T : Set B.X) ⊆ _ ↔ _
    rw [← h.action hb σ x]
    exact ⟨fun ht y hy => (hb.act σ).injective.mem_set_image.mp (ht (mem_image_of_mem _ hy)),
      fun ht => image_mono ht⟩
  refine ⟨(he Y).mpr hY.1, ?_⟩
  intro T hT hlt
  obtain ⟨T, rfl⟩ := g.surjective T
  exact hY.2 T ((he T).mp hT) (g.lt_iff_lt.mp hlt)

def conjugatesThrough (S : Set (Subvariety B.X)) (x : B.X) : Set (Subvariety B.X) :=
  {Y | x ∈ (Y : Set B.X) ∧ ∃ Z ∈ S, ∃ σ : ArithmeticAut, subvarietyAction (hb.act σ) Z = Y}

theorem conjugatesThrough_subset {S : Set (Subvariety B.X)} {F : Set (B.X → Set B.X)}
    (ha : ∀ R ∈ F, ArithmeticRelation (B := B) R)
    (hc : ∀ Y ∈ S, ∀ x ∈ (Y : Set B.X), ∃ R ∈ F, Y ∈ maximalMembers (inside (R x))) (x : B.X) :
    conjugatesThrough hb S x ⊆ ⋃ R ∈ F, maximalMembers (inside (R x)) := by
  rintro _ ⟨hx, Z, hZ, σ, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨R, hR, hr⟩ := hc Z hZ y hy
  exact mem_iUnion₂.mpr ⟨R, hR, (ha R hR).act_component hb hr σ⟩

theorem uniform_conjugatesThrough (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X))) :
    ∃ N : ℕ, ∀ x, (conjugatesThrough hb {Y} x).Finite ∧ (conjugatesThrough hb {Y} x).ncard ≤ N := by
  let T := powerEnvelope hb Y 2
  let F := diagonalSlice (n := 1) T
  have ha : ArithmeticRelation (B := B) F := arithmetic_diagonalSlice hb (n := 1)
    ((origin.power_stable B origin_stable hb 2).envelope_defined (PointExcess.power Y 2))
  obtain ⟨N, hN⟩ := (origin.power B 1).M.bound_components_segreSlice B.M T
  refine ⟨N, fun x => ?_⟩
  have hs : conjugatesThrough hb {Y} x ⊆ maximalMembers (inside (F x)) := by
    rintro _ ⟨hx, _, rfl, σ, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hx
    exact ha.act_component hb (optimum_slice_powerEnvelope hb W hY Nat.zero_lt_one (mem_power_diagonal hy 1)) σ
  obtain ⟨hf, hb'⟩ := hN (diagonal B 1 x)
  exact ⟨hf.subset hs, (ncard_le_ncard hs hf).trans hb'⟩

theorem finite_conjugates_fixing (hY : Y ∈ optima (movingSource W) (inside (hb.envelope Y : Set B.X)))
    {x : B.X} (hx : x ∈ (Y : Set B.X)) :
    ((fun σ : ArithmeticAut => subvarietyAction (hb.act σ) Y) '' {σ | hb.act σ x = x}).Finite := by
  obtain ⟨N, hN⟩ := uniform_conjugatesThrough hb W hY
  refine (hN x).1.subset ?_
  rintro _ ⟨σ, he, rfl⟩
  exact ⟨⟨x, hx, he⟩, Y, mem_singleton _, σ, rfl⟩

end
end ZilberPink.Coordinates.OwnEnvelope
