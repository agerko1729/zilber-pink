import ZilberPink.BKUFieldOde
import ZilberPink.BKUFieldOrder
import ZilberPink.BKUFieldStep

/-!
# A finite test for a flat Hodge vector over an arithmetic envelope
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Function Set Filter
open scoped Topology
noncomputable section

open CovariantRow
variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s} {V : Variation M r}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hM L)
    {u : Vec r}

def fieldEquation : Equation P.C r := ofDeRham (P.pullback D.deRham D.analytic) P.reg

def transported (u : Vec r) : Vec P.d → Vec r := column (D.c ∘ P.f) u

theorem solves_transported (u : Vec r) : (D.fieldEquation P).Solution (D.transported P u) :=
  solves_column _ _ (fun i j => (D.analytic i j).comp_of_eq P.analytic P.origin) u

def slot (u : Vec r) (j : Fin r) : Vec P.d → ℂ := Equation.pair (D.flagRow P j) (D.transported P u)

/-- Use the given plot of the arithmetic envelope, not ambient derivatives. -/
def ShortSlots (u : Vec r) : Prop :=
  ∀ j, V.label j < 0 → ∀ l : List (Fin P.d), l.length < r → iterate (D.slot P u j) l 0 = 0

theorem shortSlots_iff (hw : V.weight = 0) (hu : star u = u) :
    D.ShortSlots P u ↔ M.Near x (fun y => y ∈ (hM.envelope (ZilberPink.point x) : Set X) →
      u ∈ piece V.label (V.H D.i y) 0) := by
  rw [D.near_piece_zero_iff P hw hu]
  exact forall_congr' fun j => imp_congr_right fun _ =>
    (Equation.vanishes_iff_short (D.regular_flagRow P j) (D.solves_transported P u)).symm

theorem slot_center (hw : V.weight = 0) (hu : star u = u) (h : u ∈ piece V.label (V.H D.i x) 0)
    {j : Fin r} (hj : V.label j < 0) : D.slot P u j 0 = 0 := by
  have he := (D.eventually_piece_zero_iff P hw hu).self_of_nhds
  exact he.mp (by rwa [P.origin,L.center]) j hj

theorem field_crossing (hw : V.weight = 0) (hu : star u = u) (h : u ∈ piece V.label (V.H D.i x) 0)
    (he : ¬ D.ShortSlots P u) :
    ∃ (j : Fin r) (l : List (Fin P.d)) (i : Fin P.d), V.label j < 0 ∧ l.length + 1 < r ∧
      let b := (D.fieldEquation P).word (D.flagRow P j) l
      Equation.pair b (D.transported P u) 0 = 0 ∧ along i (Equation.pair b (D.transported P u)) 0 ≠ 0 := by
  unfold ShortSlots at he
  push Not at he
  obtain ⟨j,hj,w,hw',he⟩ := he
  have hs := D.solves_transported P u
  have hr := D.regular_flagRow P j
  obtain ⟨l,i,hl,hz,hn⟩ := Equation.crossing hr hs (D.slot_center P hw hu h hj)
    (fun hf => he ((Equation.vanishes_iff_short hr hs).mp hf w hw'))
  exact ⟨j,l,i,hj,hl,hz,hn⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
