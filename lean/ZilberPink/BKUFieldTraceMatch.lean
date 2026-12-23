import ZilberPink.BKUFieldTrace
import ZilberPink.BKUFieldPersistence
import ZilberPink.BKUFieldPositiveRegular
import ZilberPink.BKUFieldRelationRows
import ZilberPink.EulerPatch
import ZilberPink.BKUFieldRelationBound

/-!
# A test for exact return of a rational Lie projector
-/

/-!
## Exact return from linear persistence for a normalized column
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

/-- A regular linear functional, possibly depending on the base
coordinates, with constant value one along the germ. -/
def Normalized (u : Vec r) : Prop :=
  ∃ b : Vec P.d → Vec r, Regular P.C b ∧ ∀ᶠ t in 𝓝 0, Equation.pair b (D.transported P u) t = 1

theorem regular_of_normalized (h : D.Normalized P u) (hn : ¬ D.LinearFailure P u)
    (h₀ : ∀ i, D.transported P u 0 i ∈ FieldRelation.baseField (P.C.g 0)) :
    Regular P.C (D.transported P u) := by
  obtain ⟨b,hb,hy⟩ := h
  intro i
  obtain ⟨f,hf,he⟩ := FieldRelation.exists_regular_value P.C.analytic.continuousAt (h₀ i)
  let e : Vec r := Pi.single i 1
  have hu (j : Fin r) : IsAlgebraic ℚ (e j) := by
    by_cases h : j = i
    · simpa [e,h] using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))
    simpa [e,h] using (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ))
  have hf' : RegularOverAlgebraics P.C.g (fun t => -f t) := by
    simpa only [neg_one_mul] using (Fuchsian.regular_constant (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ)).neg).mul hf
  let a := fun t => e + (-f t) • b t
  have ha : Regular P.C a := fun j => (Fuchsian.regular_constant (hu j)).add (hf'.mul (hb j))
  have hp : ∀ᶠ t in 𝓝 0, Equation.pair a (D.transported P u) t = D.transported P u t i - f t := by
    filter_upwards [hy] with t ht
    change b t ⬝ᵥ D.transported P u t = 1 at ht
    simp only [Equation.pair,a,e,add_dotProduct,single_dotProduct,one_mul,smul_dotProduct,ht,smul_eq_mul,
      mul_one,sub_eq_add_neg]
  have hz : Equation.pair a (D.transported P u) 0 = 0 := by rw [hp.self_of_nhds,he,sub_self]
  have hv := (D.linearPersistence_iff P).mpr hn a ha hz
  apply hf.congr
  filter_upwards [hp,hv] with t ht ht'
  exact (sub_eq_zero.mp (ht.symm.trans ht')).symm

theorem allConjugatesMatch_iff_of_normalized (hu : u = 0 ∨ D.Normalized P u) :
    D.AllConjugatesMatch P u ↔
      (∀ i, D.transported P u 0 i ∈ FieldRelation.baseField (P.C.g 0)) ∧ ¬ D.LinearFailure P u := by
  constructor
  · intro h
    refine ⟨?_,h.firstOrderMatch.not_failure⟩
    intro i
    obtain ⟨p,q,he⟩ := h.regular i
    have hh : D.transported P u 0 i = Specialization.value (P.C.g 0) p / Specialization.value (P.C.g 0) q :=
      he.self_of_nhds.2
    rw [hh]
    exact (FieldRelation.baseField _).div_mem (FieldRelation.value_mem _ _) (FieldRelation.value_mem _ _)
  rintro ⟨h₀,hn⟩
  apply D.allConjugatesMatch_of_regular
  rcases hu with he | h
  · subst u
    intro i
    simpa only [transported,column,Matrix.mulVec_zero,Pi.zero_apply] using
      (Fuchsian.regular_constant (w:=P.C.g) (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ)))
  exact D.regular_of_normalized P h hn h₀
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch

/-! ## The projector test -/

namespace ZilberPink.Coordinates.FieldProjector

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge GradingProjector
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}

variable {hb : B.M.StableOverAlgebraics} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

/-- Membership in the generated field is stronger than algebraicity
over it. Trace supplies the normalization for a nonzero projector. -/
theorem allConjugatesMatch_iff (T : Candidate (B:=B) V x) :
    D.projectorPatch.AllConjugatesMatch P T.u ↔
      (∀ i, D.projectorPatch.transported P T.u 0 i ∈ FieldRelation.baseField (P.C.g 0)) ∧
        D.projectorPatch.HasLeibnizLifts P T.u := by
  rw [D.projectorPatch.leibnizLifts_iff_not_linearFailure]
  exact D.projectorPatch.allConjugatesMatch_iff_of_normalized P (T.trace_normalization D P)

/-- No search over automorphisms or scalars is needed when the
projector in de Rham coordinates belongs to the generated field. -/
theorem firstOrderMatch_iff_of_mem (T : Candidate (B:=B) V x)
    (h : ∀ i, D.projectorPatch.transported P T.u 0 i ∈ FieldRelation.baseField (P.C.g 0)) :
    D.projectorPatch.FirstOrderMatch P T.u ↔ D.projectorPatch.AllConjugatesMatch P T.u :=
  ⟨fun hm => (D.projectorPatch.allConjugatesMatch_iff_of_normalized P
    (T.trace_normalization D P)).mpr ⟨h,hm.not_failure⟩,fun hm => hm.firstOrderMatch⟩
end
end ZilberPink.Coordinates.FieldProjector
