import ZilberPink.Spectrum.Origin.Action
import ZilberPink.Spectrum.Origin.Rebase
import ZilberPink.Spectrum.Presentations.SamplePanel
import ZilberPink.Spectrum.Presentations.Sampling
import ZilberPink.Spectrum.Reference.Catalogue

/-!
# A reference point outside the tested catalogue

Adjoining an unheated reference need not add any sampled test.
Use the first tested endpoint as the anchor of the smaller
completion. The two midpoint distances are unchanged.
-/

namespace ZilberPink.Spectrum.Presentation
open Transport Filter
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α}

namespace Shifted.CallMap
variable {X Y : Type*} [Lattice X] [Lattice Y] {T : Shifted L X} {S : Shifted L Y}
    (F : T.CallMap S) {r : Y} {O x : X} (H : S.Tails r (F.map O))

def pull (K : S.Tails r (F.map x)) : T.Tails O x :=
  let A := H.symm.trans K
  ⟨A.f,A.integrable,A.vanishes,fun t ht => (F.call O x t).symm.trans_le (A.forward t ht),
    fun t ht => (F.call x O t).symm.trans_le (A.reverse t ht)⟩

theorem rebased_pull (K : S.Tails r (F.map x)) :
    F.rebased H (F.pull H K).point = K.point := by
  rw [F.rebased_point]
  exact Tails.point_eq _ _

theorem rebased_half (u v : T.Complete O) :
    (S.midpoints r).half (F.rebased H u) (F.rebased H v) =
      F.rebased H ((T.midpoints O).half u v) := by
  have he := (S.midpoints r).mid (F.rebased H u) (F.rebased H v)
    (F.rebased H ((T.midpoints O).half u v))
  have hh := (T.midpoints O).half_dists u v
  simp only [(F.rebased_isometry H).dist_eq] at he
  apply dist_eq_zero.mp
  apply (sq_eq_sq₀ dist_nonneg le_rfl).mp
  nlinarith only [he,congrArg (· ^ 2) hh.1,congrArg (· ^ 2) hh.2]

end Shifted.CallMap

variable {γ : Type} [Fintype γ] (P : Panel L γ) (a : Pair γ)

structure External where
  X : Type*
  [order : Lattice X]
  T : Shifted L X
  F : P.lattice.CallMap T
  O : X
  left : ∀ b, T.Tails O (F.map ((a.start b).eval P.lattice P.generator))
  right : ∀ b, T.Tails O (F.map ((a.finish b).eval P.lattice P.generator))

attribute [instance] External.order

namespace External
variable {P a} (H : External P a)

def ends : Endpoints a P :=
  ⟨_, fun b => H.F.pull (H.left false) (H.left b), fun b => H.F.pull (H.left false) (H.right b)⟩

def segment (b : Bool) : H.T.Ends H.O := ⟨_,_,H.left b,H.right b⟩

def distance := dist (H.segment false).center (H.segment true).center

theorem center (b : Bool) :
    (H.segment b).center = H.F.rebased (H.left false) (H.ends.segment b).center := by
  unfold segment Endpoints.segment Shifted.Ends.center ends
  dsimp only
  rw [← H.F.rebased_half,H.F.rebased_pull,H.F.rebased_pull]

theorem distance_eq : H.distance = H.ends.distance := by
  unfold distance Endpoints.distance
  rw [center,center,(H.F.rebased_isometry _).dist_eq]
  rfl

theorem law_left (b : Bool) :
    (P.lattice.laws H.ends.O).law (H.ends.left false).point (H.ends.left b).point =
    (H.T.laws H.O).law (H.left false).point (H.left b).point := by
  unfold ends
  dsimp only
  rw [← H.F.rebased_law (H.left false),H.F.rebased_pull,H.F.rebased_pull]

theorem law_right (b : Bool) :
    (P.lattice.laws H.ends.O).law (H.ends.left false).point (H.ends.right b).point =
    (H.T.laws H.O).law (H.left false).point (H.right b).point := by
  unfold ends
  dsimp only
  rw [← H.F.rebased_law (H.left false),H.F.rebased_pull,H.F.rebased_pull]

variable {ι : Type*} {W : ι → Panel L γ} (G : ∀ i, External (W i) a)
    (l : Filter ι) (r : ∀ i, (G i).T.Complete (G i).O)

def Controlled : Prop :=
  (∀ b, SmallTails l (fun i => ((G i).T.laws (G i).O).law (r i) ((G i).left b).point)) ∧
  (∀ b, SmallTails l (fun i => ((G i).T.laws (G i).O).law (r i) ((G i).right b).point))

variable {G l r}

theorem Controlled.tight (h : Controlled G l r) : Tight l (fun i => (G i).ends) := by
  let V i := (G i).T.laws (G i).O
  have h₀ := RelativeLaws.smallTails_reverse V (h.1 false)
  refine tight_of_reference (fun i => (G i).ends) (fun i => ((G i).ends.left false).point)
    (fun b => ?_) (fun b => ?_)
  · simp only [law_left]
    exact RelativeLaws.smallTails_triangle V h₀ (h.1 b)
  · simp only [law_right]
    exact RelativeLaws.smallTails_triangle V h₀ (h.2 b)

end External

theorem Experiments.Compares.external {ι : Type*} {G : Runs ι L} {E : Experiments G γ}
    {x : G.Samples} {n : ι → ℕ} {l : Filter ι} {a : Pair γ}
    (h : E.Compares x n a l)
    (H : ∀ i, External (E.panel x false n i) a) (K : ∀ i, External (E.panel x true n i) a)
    {u : ∀ i, (H i).T.Complete (H i).O} {v : ∀ i, (K i).T.Complete (K i).O}
    (hp : External.Controlled H l u) (hq : External.Controlled K l v) :
    Tendsto (fun i => (H i).distance^2 - (K i).distance^2) l (𝓝 0) := by
  simp only [External.distance_eq]
  exact h _ _ hp.tight hq.tight

end
end ZilberPink.Spectrum.Presentation

/-!
## The unheated reference for a sampled matrix catalogue

Only the site has to be in the original layout. Use a new
alphabet at that site. Gates with vanishing empirical second
moment at the reference preserve both directed readings
against it. They may still move a heated operand.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ] (P : Panel L γ)

structure Reference where
  site : ∀ i, (P.read i).κ
  zero : ∀ᶠ i in (L : Filter α), (P.read i).h (site i) = 0

namespace Reference
variable {P} (D : Reference P)

abbrev scales := P.scales.adjoin P.V D.site
abbrev space := (D.scales.calculus P.V).Space

def lattice : Shifted L D.space := D.scales.shifted P.V P.pos P.scale_dim

def inclusion : P.lattice.CallMap D.lattice := P.scales.embed P.V D.site P.pos P.scale_dim

def wire : Family D.scales P.V := P.scales.neutral P.V D.site P.pos P.scale_dim

def origin : D.space := (D.scales.calculus P.V).point D.wire

theorem neutral : ∀ᶠ i in (L : Filter α), (D.scales.P i).Neutral (D.wire.sys i) :=
  D.zero.mono fun i h => P.scales.neutral_at P.V D.site P.pos P.scale_dim i h

def gate (t : γ) : D.lattice.CallMap D.lattice :=
  D.scales.changeOutputs P.V P.pos P.scale_dim (fun i => (P.read i).W t) (fun i => (P.read i).hW t)

def stable (t : γ) := (D.gate t).map D.origin = D.origin

private instance (i : α) : Nonempty (P.V i) := ⟨⟨0,(P.read i).dim⟩⟩

theorem stable_of_second {t : γ}
    (h : Tendsto (fun i => (Origin.singularLaw ((P.read i).W t) ((P.read i).τ/P.R)).second)
      (L : Filter α) (𝓝 0)) : D.stable t :=
  (D.scales.origin_stable P.V P.pos P.scale_dim D.wire D.neutral
    (fun i => (P.read i).W t) (fun i => (P.read i).hW t) h).1

end Reference
end
end ZilberPink.Spectrum.Presentation

/-!
## The reference at a sampled place

Choose the unheated site on the arithmetic layouts before rescaling.
At fixed replica count the approximation constant must be uniform in
the inner limit. The place and register size can vary. See Appendix
A.2 of the manuscript and §B3 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Layout
open NumberField Adelic Thermal Filter
noncomputable section
variable {K γ : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K] [Fintype γ]
    {t : Scale} {H : Type*} {u : Ultrafilter H} {B : H → ℕ} {n R : ℝ}
    (S : H → Layout K γ) (p : ∀ i, MatrixRun K t (B i))
    (hB : Tendsto B (u : Filter H) atTop) (hs : Small u B S)
    (hn : 0 < n) (hr : 0 < R) (z : ∀ i, (p i).experiment.Ω)
    (y : ∀ i, (S i).κ) (hy : ∀ᶠ i in (u : Filter H), (S i).h (y i) = 0)

def reference : Reference (panel S p hB hs hn hr z) where
  site := y
  zero := hy.mono fun i hi => by
    change Real.sqrt n * (S i).h (y i) = 0
    rw [hi,mul_zero]

/-- A gate at the selected place fixes the adjoined reference whenever
it and its inverse satisfy the short-path estimates. -/
theorem reference_stable (a : γ) {C : ℝ}
    (ha : ∀ᶠ i in (u : Filter H), ∃ j : K →+* ℂ, InfinitePlace.mk j = (z i).1 ∧
      ∃ (x : ℝ) (A A' : Matrix (Fin (S i).d) (Fin (S i).d) ℂ),
        CauchyGate.Approx x C A (((S i).W a).map j) ∧
        CauchyGate.Approx x C A' ((((S i).W a)⁻¹).map j)) :
    (reference S p hB hs hn hr z y hy).stable a := by
  let P := panel S p hB hs hn hr z
  let D := reference S p hB hs hn hr z y hy
  letI (i : H) : Nonempty (P.V i) := ⟨⟨0,(S i).dim⟩⟩
  refine D.scales.packet_stable P.V P.pos P.scale_dim D.wire D.neutral
    (fun i => (P.read i).W a) (fun i => (P.read i).hW a)
    (fun i => (S i).W a) (fun i => (z i).1) (D:=C) (Eventually.of_forall fun _ => rfl) ?_
  exact ha.mono fun i h => ⟨((S i).det a).trans_ne one_ne_zero,h⟩

end
end ZilberPink.Spectrum.Presentation.Layout

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open FrameTaylor
noncomputable section
set_option synthInstance.maxSize 4096
variable {γ : Type} {L : FieldOfConstants}
    (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ) [NeZero d]
    (slot : Fin 4) (σ : L →+* ℂ) (y : Channel c → ℝ)
    (V : γ → Matrix (Fin (Fintype.card (Index D t s N d c)))
      (Fin (Fintype.card (Index D t s N d c))) L)
    (hV : ∀ j, (V j).det = 1)

@[simp] theorem queryLayout_none : (queryLayout D t s N d c slot σ y V hV).h none = 0 := rfl

end
end ZilberPink.CauchyGate.WireProgram.Cloud
