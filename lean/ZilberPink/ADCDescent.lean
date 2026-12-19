import ZilberPink.ADCArithmetic
import ZilberPink.ADCCountable
import ZilberPink.ADCRational
import ZilberPink.SPArithmetic
import ZilberPink.ArithmeticLine
import ZilberPink.ProjectiveDensity

/-!
# Descent of a single-valued comparison

The countability condition concerns the actual functions in
fixed coordinates. Isomorphism classes of local systems alone
do not supply this condition.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Set Filter
open scoped Topology Matrix.Norms.Frobenius

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (h : M.StableOverAlgebraics) {f : X → ℂ}

noncomputable def conjugateScalar (σ : ArithmeticAut) (f : X → ℂ) : X → ℂ :=
  σ ∘ f ∘ (h.act σ).symm

private theorem act_line (σ : ArithmeticAut) (y : AffineLine.Space ∅) :
    AffineLine.coord (AffineLine.stable.act σ y) = σ (AffineLine.coord y) := by
  have he := (AffineLine.stable.chart_act σ (x := y) (j := 0) (by simp)).2
  simpa using congrFun he 1

theorem image_scalarGraph (σ : ArithmeticAut) (f : X → ℂ) :
    (M.stableOverAlgebraics_segre (AffineLine.model ∅) h AffineLine.stable).act σ '' M.scalarGraph f =
      M.scalarGraph (h.conjugateScalar σ f) := by
  let L := AffineLine.model ∅
  let H := M.stableOverAlgebraics_segre L h AffineLine.stable
  have he (u : M.Product L) : H.act σ u ∈ M.scalarGraph (h.conjugateScalar σ f) ↔ u ∈ M.scalarGraph f := by
    rw [M.act_segre L h AffineLine.stable]
    change σ (f ((h.act σ).symm (h.act σ u.fst))) = AffineLine.coord (AffineLine.stable.act σ u.snd) ↔
      f u.fst = AffineLine.coord u.snd
    rw [Homeomorph.symm_apply_apply,act_line,σ.injective.eq_iff]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact (he u).mpr hu
  intro u hu
  obtain ⟨v,rfl⟩ := (H.act σ).surjective u
  exact ⟨v,(he v).mp hu,rfl⟩

theorem scalarGraph_of_countable_conjugates (hf : IsClosed (M.scalarGraph f))
    (hc : (range fun σ => h.conjugateScalar σ f).Countable) :
    Chow.DefinedOverAlgebraics (M.segre (AffineLine.model ∅)).chow (M.scalarGraph f) := by
  apply (M.stableOverAlgebraics_segre _ h AffineLine.stable).definedOverAlgebraics_of_countable_orbit hf
  apply (hc.image M.scalarGraph).mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ,rfl⟩,(h.image_scalarGraph σ f).symm⟩

theorem regular_matrix_of_countable_conjugates {F : X → Mat r}
    (ha : ∀ x, M.GermAnalytic F x) (hm : M.MeromorphicEnds F)
    (hc : ∀ i j, (range fun σ => h.conjugateScalar σ (fun x => F x i j)).Countable)
    {u : Vec d → X} (hu : M.Plot u) {k : Fin n} (hk : M.rep (u 0) k ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, u t ∈ M.arithmeticClosure {u 0}) (i j : Fin r) :
    RegularOverAlgebraics (M.chart k ∘ u) (fun t => F (u t) i j) :=
  regular_of_arithmetic_graph (h.scalarGraph_of_countable_conjugates (hm.isClosed_entryGraph ha i j) (hc i j)) hu hk he

end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
