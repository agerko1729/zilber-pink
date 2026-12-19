import ZilberPink.ReadingShear

/-!
# The two-sided ambiguity estimate by refining two readings jointly
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


namespace ReadingPlanes
variable {Ω X : Type} [Fintype Ω] [MetricSpace X] (R : ReadingPlanes Ω X)

/-- Only distances from a full reading to its refinement are prescribed.
    No compatibility of triple metric products is required. -/
def Refinements : Prop :=
  ∀ {B C : Type} [Fintype B] [Fintype C] (f : Ω → B) (g : Ω → C),
    dist (R.read f) (R.read (fun x => (f x,g x))) ^ 2 = uniformConditional f g

variable {B C : Type} [Fintype B] [Fintype C]

theorem Refinements.upper (h : R.Refinements) (f : Ω → B) (g : Ω → C) :
    dist (R.read f) (R.read g) ≤ Real.sqrt (uniformConditional f g) + Real.sqrt (uniformConditional g f) := by
  have he : R.read (fun x => (g x,f x)) = R.read (fun x => (f x,g x)) :=
    R.relabel (fun x => (f x,g x)) (Equiv.prodComm _ _)
  rw [← h f g,← h g f,he,Real.sqrt_sq dist_nonneg,Real.sqrt_sq dist_nonneg,dist_comm (R.read g)]
  exact dist_triangle _ _ _

variable {D : Type} [Fintype D] [DecidableEq D] {t s : ℕ}
  {T : ReadingPlanes (Labels D t s) X}

theorem Refinements.shearBound (h : T.Refinements) : T.ShearBound :=
  fun _ _ => h.upper T _ _

end ReadingPlanes

end
end ZilberPink.Entropy
