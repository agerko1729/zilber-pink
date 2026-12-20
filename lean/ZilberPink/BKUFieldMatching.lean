import ZilberPink.BKUFieldSeparation
import ZilberPink.BKUFieldReal

/-!
# A local conjugacy test on the line of a flat section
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

/-- For each nearby conjugate of the base, an automorphism and a
scalar may be chosen afresh. The required accuracy is relative
to the displacement of the base alone. -/
def FirstOrderMatch (u : Vec r) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, P.C.g t = σ ∘ P.C.g 0) →
    ∃ τ : ArithmeticAut, P.C.g t = τ ∘ P.C.g 0 ∧ ∃ a : ℂ,
      dist (D.transported P u t) (a • (τ ∘ D.transported P u 0)) ≤ ε * dist (P.C.g t) (P.C.g 0)

def FirstOrderReal (u : Vec r) : Prop := FieldTransport.FirstOrderReal P.C (D.c ∘ P.f) u

variable {D P}

theorem FirstOrderMatch.not_failure (h : D.FirstOrderMatch P u) : ¬ D.LinearFailure P u := by
  intro he
  obtain ⟨ε,hε,h'⟩ := he.frequently_separated
  obtain ⟨t,⟨hc,ht⟩,hk⟩ := (h'.and_eventually (h ε hε)).exists
  obtain ⟨τ,hτ,a,ha⟩ := hk hc
  exact (ht τ hτ a).not_ge ha

theorem FirstOrderReal.not_failure (h : D.FirstOrderReal P u) (hu : star u = u) :
    ¬ D.LinearFailure P u := by
  intro he
  obtain ⟨i,h'⟩ := he.non_tangent
  have ha (k j) : AnalyticAt ℂ (fun t => (D.c ∘ P.f) t k j) 0 :=
    (D.analytic k j).comp_of_eq P.analytic P.origin
  have hi : ((D.c ∘ P.f) 0).det ≠ 0 := by simpa only [Function.comp_apply,P.origin] using D.invertible
  have hm := FieldTransport.FirstOrderReal.horizontal ha hi hu h (Pi.single i 1)
  apply h'
  rw [show D.markedColumn P u 0 = FieldTransport.origin (M.chart L.j x) (D.c ∘ P.f) u by
    rw [markedColumn,P.C.center];rfl]
  exact hm

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
