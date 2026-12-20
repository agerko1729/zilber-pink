import ZilberPink.ZilberPinkStatement
import ZilberPink.ClosedAtypicalModel

/-!
# The locus conclusion is independent of the chosen period model at a fixed level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} {D : StalkVariation B.M r} {z : B.X}
  {Γ : Subgroup (RationalChange r)} {hg : D.atlas.monodromyGroup z ≤ Γ}

variable {T : Type} [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ}
  {N : ProjectiveModel T m} (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N)

theorem locusAtLevel_of_finite (hd : DenseRange F.f) (h : FiniteUnion (D.atlas.algebraicAtypical F.regular)) :
    LocusAtLevel B D z Γ hg := by
  obtain ⟨hf,he,hc⟩ := finiteLocus_of_finite_max B.smooth.1 _ h.finite_maximal
  exact ⟨T,inferInstance,inferInstance,m,N,F,hd,hf,he,hc,F.atypical_ne_univ (B:=B) hd⟩

theorem locusAtLevel_iff_finite (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hd : DenseRange F.f) :
    LocusAtLevel B D z Γ hg ↔ FiniteUnion (D.atlas.algebraicAtypical F.regular) := by
  refine ⟨?_,locusAtLevel_of_finite (B:=B) (D:=D) F hd⟩
  rintro ⟨W,i,j,k,M,G,he,hf,_⟩
  letI := i
  letI := j
  rw [← F.atypical_eq hl.domain hd,G.atypical_eq hl.domain he]
  exact (finiteUnion_iff_maximal B.smooth.1).mpr hf

/-- Zariski closedness of the *union* suffices. -/
theorem locusAtLevel_iff_closed (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hd : DenseRange F.f) :
    LocusAtLevel B D z Γ hg ↔ IsClosed (locus (D.atlas.algebraicAtypical F.regular)) :=
  (locusAtLevel_iff_finite (B:=B) (D:=D) F hl hd).trans
    (closed_locus_iff_finite B (F.countable_atypical (B:=B))).symm

end
end ZilberPink.Coordinates
