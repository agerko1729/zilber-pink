import ZilberPink.SlopeMonodromyDrop

/-!
# The defect condition for the moving orbit dimension

Subtracting the moving orbit dimension from the full orbit
dimension gives an order-reversing function of the input.
The moving optimality test through a given point coincides
with ordinary optimality after adjoining just that fiber.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem defect_condition : Antitone (fun Y : Subvariety B.X => W.V.data.a Y - slope W Y) := by
  intro Y Z hz
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  have hr : (adjoin W [x]).V.LocalHodgeRepresentation W.V :=
    ((samples W [x]).V.directSum_quotient_right W.V ((samples W [x]).weight.trans W.weight.symm)).representation
  have he := hr.increment B.smooth hz
  rw [adjoin_domain W hx List.mem_cons_self,adjoin_domain W (hz hx) List.mem_cons_self] at he
  dsimp only
  omega

def movingSource (Y : Subvariety B.X) : ℤ := slope W Y - sdim Y

def movingPeriod (Y : Subvariety B.X) : ℤ := slope W Y - W.V.data.p Y

theorem source_optima (U : Set (Subvariety B.X)) : optima W.V.data.e U ⊆ optima (movingSource W) U := by
  apply optima_subset_of_increments
  intro Y _ Z _ hz
  have h := defect_condition W hz.le
  change W.V.data.a Z - slope W Z ≤ W.V.data.a Y - slope W Y at h
  rw [movingSource,movingSource,Variation.source_defect_sdim,Variation.source_defect_sdim]
  omega

theorem period_optima (U : Set (Subvariety B.X)) : optima W.V.data.δ U ⊆ optima (movingPeriod W) U := by
  apply optima_subset_of_increments
  intro Y _ Z _ hz
  have h := defect_condition W hz.le
  change W.V.data.a Z - slope W Z ≤ W.V.data.a Y - slope W Y at h
  change W.V.data.a Z - W.V.data.p Z - (W.V.data.a Y - W.V.data.p Y) ≤ movingPeriod W Z - movingPeriod W Y
  rw [movingPeriod,movingPeriod]
  omega

private theorem optimal_of_shift {α : Type} [PartialOrder α] {Y : α} {f g : α → ℤ}
    (U : Set α) (c : ℤ) (he : ∀ Z, Y ≤ Z → g Z = f Z + c) :
    Y ∈ optima f U ↔ Y ∈ optima g U := by
  have h (Z : α) (hz : Y < Z) : f Y < f Z ↔ g Y < g Z := by
    rw [he Y le_rfl,he Z hz.le]
    omega
  exact ⟨fun ⟨hy,hm⟩ => ⟨hy,fun Z hu hz => (h Z hz).mp (hm Z hu hz)⟩,
    fun ⟨hy,hm⟩ => ⟨hy,fun Z hu hz => (h Z hz).mpr (hm Z hu hz)⟩⟩

variable {Y : Subvariety B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) (U : Set (Subvariety B.X))

include hx in
theorem source_optimal_iff :
    Y ∈ optima (movingSource W) U ↔ Y ∈ optima (adjoin W [x]).V.data.e U := by
  apply optimal_of_shift U (size W [x])
  intro Z hz
  rw [Variation.source_defect_sdim,adjoin_domain W (hz hx) List.mem_cons_self,movingSource]
  omega

include hx in
theorem period_optimal_iff :
    Y ∈ optima (movingPeriod W) U ↔ Y ∈ optima (adjoin W [x]).V.data.δ U := by
  apply optimal_of_shift U (size W [x])
  intro Z hz
  change (adjoin W [x]).V.data.a Z - (adjoin W [x]).V.data.p Z = _
  rw [adjoin_period,adjoin_domain W (hz hx) List.mem_cons_self,movingPeriod]
  omega

theorem countable_source_optima_through (y : B.X) {A : Set B.X} (ha : IsClosed A) :
    {Z ∈ optima (movingSource W) (inside A) | y ∈ (Z : Set B.X)}.Countable :=
  ((adjoin W [y]).V.countable_optima_smooth B.smooth ((adjoin W [y]).V.closedTransported B.smooth) ha).mono
    (fun _ h => (source_optimal_iff W h.2 _).mp h.1)

end
end ZilberPink.Coordinates.JointGrowth
