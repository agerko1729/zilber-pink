import ZilberPink.Constant
import ZilberPink.DominatingModel
import ZilberPink.DominatingSheet

/-!
# The classical topology of a projective model

The base `X` keeps its Zariski topology. Its type of classical
points has the same elements, with neighborhoods given by
the ordinary complex topology of the affine coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The points of the model, equipped below with the classical topology. -/
def Points (_ : ProjectiveModel X n) := X

variable (M : ProjectiveModel X n)

def point (x : X) : M.Points := x

def value (z : M.Points) : X := z

@[simp] theorem point_value (z : M.Points) : M.point (M.value z) = z := rfl

@[simp] theorem value_point (x : X) : M.value (M.point x) = x := rfl

instance pointsTopology : TopologicalSpace M.Points where
  IsOpen U := ∀ x, M.point x ∈ U → M.Near x (fun y => M.point y ∈ U)
  isOpen_univ := fun x _ => M.near_of_forall x fun _ => mem_univ _
  isOpen_inter _ _ hU hV x hx := (hU x hx.1).and (hV x hx.2)
  isOpen_sUnion _ hU x hx := by
    obtain ⟨U, hu, hx'⟩ := hx
    exact (hU U hu x hx').mono fun _ hy => ⟨U, hu, hy⟩

theorem isOpen_points_iff (U : Set M.Points) :
    IsOpen U ↔ ∀ x, M.point x ∈ U → M.Near x (fun y => M.point y ∈ U) := Iff.rfl

/-- The chart-based neighborhood predicate is exactly eventual
truth in the topology on complex points. -/
theorem eventually_point_iff (x : X) (P : M.Points → Prop) :
    (∀ᶠ z in 𝓝 (M.point x), P z) ↔ M.Near x (fun y => P (M.point y)) := by
  constructor
  · intro h
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp h
    exact ((M.isOpen_points_iff U).mp ho x hx).mono fun _ hy => hU hy
  · intro h
    let U := {z : M.Points | M.Near (M.value z) (fun y => P (M.point y))}
    have ho : IsOpen U := (M.isOpen_points_iff U).mpr fun y hy => Near.near hy
    refine mem_nhds_iff.mpr ⟨U, ?_, ho, h⟩
    intro z hz
    have he : M.Near (M.value z) (fun y => P (M.point y)) := hz
    exact he.self

/-- Zariski open sets are classically open. -/
theorem continuous_value : Continuous M.value := by
  apply continuous_def.mpr
  intro U ho
  exact (M.isOpen_points_iff _).mpr fun _ hx => M.near_of_isOpen ho hx

variable {M}

theorem Plot.continuousAt_point {d : ℕ} {f : Vec d → X} (hf : M.Plot f) :
    ContinuousAt (M.point ∘ f) 0 := by
  intro U hU
  exact hf.eventually_of_near ((M.eventually_point_iff (f 0) (· ∈ U)).mp hU)

theorem continuousOn_point_of_plots {d : ℕ} {f : Vec d → X} {U : Set (Vec d)}
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) : ContinuousOn (M.point ∘ f) U := by
  intro t ht
  have hsub : ContinuousAt (fun z : Vec d => z - t) t := continuousAt_id.sub continuousAt_const
  have ha := (hf t ht).continuousAt_point.comp_of_eq hsub (sub_self t)
  simp only [Function.comp_def, add_sub_cancel] at ha
  exact ha.continuousWithinAt

end ZilberPink.Coordinates.ProjectiveModel
