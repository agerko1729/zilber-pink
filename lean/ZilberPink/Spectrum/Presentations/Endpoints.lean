import ZilberPink.Spectrum.Presentations.Readings
import ZilberPink.Spectrum.Presentations.Segments

/-!
# The fixed expressions read at both places

One test of two approximate midpoints subtracts the volume
of the first from that of its join with a shift of the second.
The expressions for both operands are fixed before sampling.
This realizes the two orientations in Appendix A.3.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport
open scoped Topology
noncomputable section

/-- The two segments specified by a fixed list of instructions. -/
structure Pair (γ : Type) where
  start : Bool → Expr γ
  finish : Bool → Expr γ

variable {γ : Type} (A : Pair γ)

def Pair.approx (M : Mesh) (i : Bool) := (A.start i).mesh (A.finish i) M

/-- The two expressions in the difference giving a directed threshold test. -/
def Pair.term (M : Mesh) (rev : Bool) (r : ℝ) (joined : Bool) :=
  if joined then (A.approx M rev).threshold (A.approx M (!rev)) r else A.approx M rev

variable [Fintype γ] {α : Type*} {L : Ultrafilter α} (P : Panel L γ)

/-- Tail bounds at this particular sampling of the cloud. -/
structure Endpoints where
  O : P.space
  left : ∀ i, P.lattice.Tails O ((A.start i).eval P.lattice P.generator)
  right : ∀ i, P.lattice.Tails O ((A.finish i).eval P.lattice P.generator)

namespace Endpoints
variable {A P} (H : Endpoints A P)

def segment (i : Bool) : P.lattice.Ends H.O :=
  ⟨_,_,H.left i,H.right i⟩

def geometry : Segments := (H.segment false).segments (H.segment true)

def distance := dist (H.segment false).center (H.segment true).center

theorem second : H.geometry.midpoints.second = H.distance^2 := (H.segment false).second (H.segment true)

theorem threshold (M : Mesh) (rev : Bool) (z : ℚ) :
    Tendsto (fun i => (P.run (A.term M rev z true)).original i -
      (P.run (A.term M rev z false)).original i) (L : Filter α)
        (𝓝 (H.geometry.volumeTest M rev z)) := by
  let a i := A.approx M i
  have he (i) : (a i).eval P.lattice P.generator =
      P.lattice.mesh (H.segment i).start (H.segment i).finish M :=
    Expr.eval_mesh _ _ _ _ _
  have ht := (a rev).call_eq (a (!rev)) P.lattice P.generator (z:ℝ)
  rw [P.value_run,P.value_run,he,he] at ht
  apply (Asymptotic.mk_eq_const (L : Filter α) _ _).mp
  change Asymptotic.mk _ ((P.run ((a rev).threshold (a (!rev)) z)).original -
    (P.run (a rev)).original) = _
  rw [map_sub]
  change (P.run _).value - (P.run _).value = _
  rw [← ht]
  have hu := ((H.left rev).mesh (H.right rev) M).call_eq
    ((H.left (!rev)).mesh (H.right (!rev)) M) z
  cases rev
  · exact hu
  unfold geometry Shifted.Ends.segments
  dsimp only
  rw [(P.lattice.laws H.O).reverse]
  exact hu

end Endpoints
end
end ZilberPink.Spectrum.Presentation
