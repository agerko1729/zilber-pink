import ZilberPink.ACPClosed
import ZilberPink.ADCRegular
import ZilberPink.SPProjection
import ZilberPink.GermAnalytic

/-!
# Meromorphic disk criterion for an algebraic graph

The source may be singular. Holomorphy on the source is
given by local analytic extensions in its affine charts.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Energy.Hermitian
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {S : Set X}

theorem PlotPrincipal.isClosed_iff_meromorphicDiskTest (h : M.PlotPrincipal S)
    (hc : IsClosed (M.value ⁻¹' S)) : IsClosed S ↔ M.MeromorphicDiskTest S :=
  ⟨M.meromorphicDiskTest_of_isClosed,h.isClosed_of_meromorphic hc⟩

def MeromorphicEnds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : ProjectiveModel X n) (f : X → E) : Prop :=
  ∀ g : ℂ → X, (∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt g t) → M.MeromorphicCurveAt g 0 →
    MeromorphicAt (f ∘ g) 0

theorem MeromorphicEnds.pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : X → E} {b : Y → X} (h : M.MeromorphicEnds f) (hb : N.RegularInCharts M b) :
    N.MeromorphicEnds (f ∘ b) :=
  fun g hg hm => h (b ∘ g) (fun t ht => hb.holomorphicCurveAt (hg t ht)) (hb.meromorphicCurveAt hm)

theorem MeromorphicEnds.eq_test {f g : X → ℂ} (hf : M.MeromorphicEnds f) (hg : M.MeromorphicEnds g) :
    M.MeromorphicDiskTest {x | f x = g x} := by
  intro b hb hm hh
  rcases ((hf b hb hm).fun_sub (hg b hb hm)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h.mono fun _ ht => sub_eq_zero.mp ht
  obtain ⟨t,ht,he⟩ := (hh.and_eventually h).exists
  exact (he (sub_eq_zero.mpr ht)).elim

theorem isClosed_segre_eq {f : X → ℂ} {g : Y → ℂ}
    (hf : ∀ x, M.GermAnalytic f x) (hg : ∀ y, N.GermAnalytic g y)
    (hF : M.MeromorphicEnds f) (hG : N.MeromorphicEnds g) :
    IsClosed {u : M.Product N | f u.fst = g u.snd} := by
  let S := {u : M.Product N | f u.fst = g u.snd}
  have hp : (M.segre N).PlotPrincipal S := by
    intro d a ha
    have h₁ := (hf _).plot ((M.regular_fst N).preservesPlots ha)
    have h₂ := (hg _).plot ((M.regular_snd N).preservesPlots ha)
    exact ⟨_,h₁.fun_sub h₂,.of_forall fun t => sub_eq_zero.symm⟩
  have hc : Continuous (f ∘ M.value) := continuous_iff_continuousAt.mpr fun x => (hf (M.value x)).continuousAt
  have hd : Continuous (g ∘ N.value) := continuous_iff_continuousAt.mpr fun x => (hg (N.value x)).continuousAt
  exact hp.isClosed_of_meromorphic
    (isClosed_eq (hc.comp (M.regular_fst N).onPoints.continuous) (hd.comp (M.regular_snd N).onPoints.continuous))
    ((hF.pullback (M.regular_fst N)).eq_test (hG.pullback (M.regular_snd N)))

def scalarGraph (M : ProjectiveModel X n) (f : X → ℂ) : Set (M.Product (AffineLine.model ∅)) :=
  {u | f u.fst = AffineLine.coord u.snd}

theorem isClosed_scalarGraph {f : X → ℂ} (hf : ∀ x, M.GermAnalytic f x) (hm : M.MeromorphicEnds f) :
    IsClosed (M.scalarGraph f) := by
  refine isClosed_segre_eq (N := AffineLine.model ∅) (g := AffineLine.coord) hf ?_ hm ?_
  · intro y
    exact ⟨0,by simp,fun t => t 1,analyticAt_pi_iff.mp analyticAt_id 1,
      (AffineLine.model ∅).near_of_forall y (fun _ => by simp)⟩
  intro g _ hg
  simpa only [Function.comp_def,AffineLine.chart_zero,Matrix.cons_val_one,Matrix.cons_val_zero] using hg.chart 0 1

end ZilberPink.Coordinates.ProjectiveModel
