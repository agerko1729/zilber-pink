import ZilberPink.Spectrum.Presentations.SegmentTails
import ZilberPink.Spectrum.Presentations.TailCriterion

/-!
# Constructing segment endpoints from row estimates

Compare both orientations of each original row test with the
threshold integrals of a probability law with finite second moment.
This puts the four endpoints in one metric completion. Quadratic
tail bounds for the comparison laws then suffice for Appendix A.3.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport
noncomputable section
variable {γ : Type} [Fintype γ] {α : Type*} {L : Ultrafilter α}

namespace Panel
variable (P : Panel L γ) (e f : Expr γ)

/-- Take the difference in signal units before passing to the quotient.
Each term is given by `Panel.original_queries`. -/
def rowCall (t : ℝ) : Asymptotic (L : Filter α) :=
  Asymptotic.mk _ ((P.run (e.threshold f t)).original - (P.run e).original)

theorem rowCall_eq (t : ℝ) :
    P.rowCall e f t = P.lattice.call (e.eval P.lattice P.generator) (f.eval P.lattice P.generator) t := by
  rw [Expr.call_eq,P.value_run,P.value_run,rowCall,map_sub]
  rfl

structure RowEnvelope (μ : Law) : Prop where
  forward : ∀ t, 0 ≤ t → P.rowCall e f t ≤ Asymptotic.const _ (μ.test false t)
  reverse : ∀ t, 0 ≤ t → P.rowCall f e t ≤ Asymptotic.const _ (μ.test true t)

namespace RowEnvelope
variable {P e f} {μ : Law} (H : P.RowEnvelope e f μ)
local notation "o" => e.eval P.lattice P.generator
local notation "x" => f.eval P.lattice P.generator

def tails : P.lattice.Tails o x :=
  P.lattice.tails_of_law_le μ
    (fun t ht => (P.rowCall_eq e f t).symm.le.trans (H.forward t ht))
    (fun t ht => (P.rowCall_eq f e t).symm.le.trans (H.reverse t ht))

theorem dominated (r : P.lattice.Tails o o) :
    ((P.lattice.laws o).law r.point H.tails.point).Dominated μ := by
  intro t ht
  unfold Law.firstAbove
  rw [(P.lattice.laws o).reverse]
  apply add_le_add
  · apply (Asymptotic.const_le (L : Filter α) _ _).mp
    rw [← r.call_eq H.tails,← P.rowCall_eq]
    exact H.forward t ht
  · apply (Asymptotic.const_le (L : Filter α) _ _).mp
    rw [← H.tails.call_eq r,← P.rowCall_eq]
    exact H.reverse t ht

end RowEnvelope
end Panel

/-- The reference expression and the comparison laws can depend
on the outer index. No points of the completion are inputs. -/
structure EndpointControl {ι : Type*} (a : Pair γ) (P : ι → Panel L γ) (l : Filter ι) where
  reference : ι → Expr γ
  startLaw : Bool → ι → Law
  finishLaw : Bool → ι → Law
  start : ∀ b i, (P i).RowEnvelope (reference i) (a.start b) (startLaw b i)
  finish : ∀ b i, (P i).RowEnvelope (reference i) (a.finish b) (finishLaw b i)
  startTails : ∀ b, SmallTails l (startLaw b)
  finishTails : ∀ b, SmallTails l (finishLaw b)

namespace EndpointControl
variable {ι : Type*} {a : Pair γ} {P : ι → Panel L γ} {l : Filter ι} (H : EndpointControl a P l)

def ends (i : ι) : Endpoints a (P i) where
  O := (H.reference i).eval (P i).lattice (P i).generator
  left b := (H.start b i).tails
  right b := (H.finish b i).tails

theorem tight : Tight l H.ends := by
  let r i := (P i).lattice.tails_bounded (H.ends i).O ((P i).lattice.anchor (H.ends i).O)
  refine tight_of_reference H.ends (fun i => (r i).point) (fun b => ?_) (fun b => ?_)
  · exact Law.smallTails_of_dominated (Eventually.of_forall fun i =>
      (H.start b i).dominated (r i)) (H.startTails b)
  · exact Law.smallTails_of_dominated (Eventually.of_forall fun i =>
      (H.finish b i).dominated (r i)) (H.finishTails b)

end EndpointControl
end
end ZilberPink.Spectrum.Presentation
