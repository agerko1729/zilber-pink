import ZilberPink.Spectrum.Reference.Places
import ZilberPink.Spectrum.Reference.Products

/-!
# Endpoint control by one ungated product

The ordinary factors, numbering and temperatures are common.
If every gate stabilizes the neutral reference, each of the
four laws from that reference is exactly the law of the
ungated product. No comparison of the two product laws at
different places is required. See Appendix A.2–A.3.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ] {P : Panel L γ}

def Pair.ofLabels (a b : Bool → γ) : Pair γ :=
  ⟨fun i => Expr.leaf (a i),fun i => Expr.leaf (b i)⟩

namespace Reference
variable (D : Reference P) (s t : γ)

def product : D.space := D.inclusion.map (P.source s)
def endpoint : D.space := D.inclusion.map ((Expr.leaf t).eval P.lattice P.generator)

theorem endpoint_eq : D.endpoint t = (D.gate t).map (D.product s) := by
  unfold endpoint product
  change D.inclusion.map (P.lattice.sh 0 (P.generator t)) = _
  rw [P.lattice.zero,P.generator_source s t]
  exact P.scales.embed_change P.V D.site P.pos P.scale_dim _ (fun i => (P.read i).hW t) _

def here := D.lattice.tails_bounded D.origin (D.lattice.anchor D.origin)

def law {x : D.space} (K : D.lattice.Tails D.origin x) :=
  (D.lattice.laws D.origin).law D.here.point K.point

variable (H : D.lattice.Tails D.origin (D.product s)) (h : D.stable t)

def gated : D.lattice.Tails D.origin (D.endpoint t) := by
  rw [D.endpoint_eq s t,← h]
  exact (D.gate t).tails H

theorem law_gated : D.law (D.gated s t H h) = D.law H := by
  apply Law.ext_test
  intro r
  apply Asymptotic.const_injective (L : Filter α)
  unfold law
  rw [← Shifted.Tails.call_eq,← Shifted.Tails.call_eq,D.endpoint_eq s t]
  have he := (D.gate t).call D.origin (D.product s) r
  rw [h] at he
  exact he

end Reference

/-- The four gates only have to stabilize the reference. -/
structure ProductData (P : Panel L γ) (a b : Bool → γ) where
  ref : Reference P
  source : ref.lattice.Tails ref.origin (ref.product (a false))
  start : ∀ j, ref.stable (a j)
  finish : ∀ j, ref.stable (b j)

namespace ProductData
variable {a b : Bool → γ} (H : ProductData P a b)

def data : External P (Pair.ofLabels a b) where
  X := H.ref.space
  T := H.ref.lattice
  F := H.ref.inclusion
  O := H.ref.origin
  left j := H.ref.gated _ _ H.source (H.start j)
  right j := H.ref.gated _ _ H.source (H.finish j)

def law := H.ref.law H.source

variable {ι : Type*} {l : Filter ι} {P' : ι → Panel L γ} (K : ∀ i, ProductData (P' i) a b)

theorem controlled (h : SmallTails l (fun i => (K i).law)) :
    External.Controlled (fun i => (K i).data) l (fun i => (K i).ref.here.point) := by
  constructor
  · intro j
    change SmallTails l (fun i => (K i).ref.law ((K i).ref.gated _ _ (K i).source ((K i).start j)))
    simp only [Reference.law_gated]
    exact h
  intro j
  change SmallTails l (fun i => (K i).ref.law ((K i).ref.gated _ _ (K i).source ((K i).finish j)))
  simp only [Reference.law_gated]
  exact h

end ProductData

/-- Apply to a fixed experiment after simultaneous selection. The
small-tail hypotheses concern only the two ungated products. -/
theorem Experiments.Compares.gates {ι : Type*} {G : Runs ι L} {E : Experiments G γ}
    {x : G.Samples} {n : ι → ℕ} {l : Filter ι} {a b : Bool → γ}
    (h : E.Compares x n (Pair.ofLabels a b) l)
    (H : ∀ i, ProductData (E.panel x false n i) a b) (K : ∀ i, ProductData (E.panel x true n i) a b)
    (hp : SmallTails l (fun i => (H i).law)) (hq : SmallTails l (fun i => (K i).law)) :
    Tendsto (fun i => (H i).data.distance^2 - (K i).data.distance^2) l (𝓝 0) :=
  h.external _ _ (ProductData.controlled H hp) (ProductData.controlled K hq)

end
end ZilberPink.Spectrum.Presentation
