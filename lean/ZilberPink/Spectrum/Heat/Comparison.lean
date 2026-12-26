import ZilberPink.Spectrum.Heat.Bounds

/-!
# Comparing two sampled midpoint distances from matrix bounds

Supply the physical layout counts, positions and short-path
bounds. The ungated product belongs to the reference component
and has uniformly vanishing quadratic tails. These conclusions
do not identify its law with a specified Gaussian, or identify
the padding correction with a Hodge distance.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport NumberField
open scoped Topology
noncomputable section
variable {I H : Type*} {L : Ultrafilter H} {γ : Type} [Fintype γ]

theorem Panel.Heated.mono {P : Panel L γ} {c d : ℝ} (h : P.Heated c) (hd : c ≤ d) :
    P.Heated d :=
  Filter.Eventually.mono h fun _ hi => ⟨hi.1.trans hd, hi.2.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))⟩

theorem ProductData.smallTails {a b : Bool → γ} {P : I → Panel L γ} {l : Filter I}
    (K : ∀ i, ProductData (P i) a b) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in l, (P i).Heated C) : SmallTails l (fun i => (K i).law) :=
  Heat.small_tails (by positivity : 0 < 2*C+1) (h.mono fun i hi t ht =>
    ((K i).ref.estimate_of_heated (a false) hc hi).bound (K i).source t ht)

namespace Experiments
variable {G : Runs I L} (E : Experiments G γ) (x : G.Samples) (n : I → ℕ)

private abbrev reading (v : Bool) (i : I) (j : H) :=
  if v then (x i j).2.val else (x i j).1.val

/-- At each place both the gate and its inverse approximate
contractions. The constant need only be uniform in the
inner limit. -/
def Short (t : γ) (v : Bool) (i : I) := ∃ C : ℝ, ∀ᶠ j in (L : Filter H),
  let S := E.S i (n i) j
  ∃ σ : G.K i →+* ℂ, InfinitePlace.mk σ = (reading x v i j).1 ∧
    ∃ (u : ℝ) (p q : Matrix (Fin S.d) (Fin S.d) ℂ),
      CauchyGate.Approx u C p ((S.W t).map σ) ∧ CauchyGate.Approx u C q (((S.W t)⁻¹).map σ)

/-- Layout data for four prescribed labels of a fixed experiment. -/
structure Inputs (a b : Bool → γ) where
  site : ∀ i j, (E.S i (n i) j).κ
  zero : ∀ i, ∀ᶠ j in (L : Filter H), (E.S i (n i) j).h (site i j) = 0
  C : I → ℝ
  pos : ∀ i, 1 ≤ C i
  counts : ∀ i, ∀ᶠ j in (L : Filter H), (E.S i (n i) j).Heated (G.t i) (G.copies (n i)) (G.B j) (C i) (E.R i)
  start : ∀ v i j, E.Short x n (a j) v i
  finish : ∀ v i j, E.Short x n (b j) v i

namespace Inputs
variable {E x n} {a b : Bool → γ} (K : E.Inputs x n a b) (v : Bool) (i : I)

def ref : Reference (E.panel x v n i) :=
  Layout.reference _ _ G.grows (E.small i (n i)) (G.hn _) (E.pos i) (reading x v i) (K.site i) (K.zero i)

theorem heated : (E.panel x v n i).Heated (K.C i ^ 5) :=
  Layout.panel_heated _ _ G.grows (E.small i (n i)) (G.hn _) (E.pos i) (reading x v i) (K.pos i) (K.counts i)

theorem stable {t : γ} (h : E.Short x n t v i) : (K.ref v i).stable t := by
  obtain ⟨c,hc⟩ := h
  exact Layout.reference_stable _ _ G.grows (E.small i (n i)) (G.hn _) (E.pos i) (reading x v i)
    (K.site i) (K.zero i) t hc

def product : ProductData (E.panel x v n i) a b where
  ref := K.ref v i
  source := ((K.ref v i).estimate_of_heated (a false) (pow_nonneg (zero_le_one.trans (K.pos i)) _)
    (K.heated v i)).source
  start j := K.stable v i (K.start v i j)
  finish j := K.stable v i (K.finish v i j)

def distance := (K.product v i).data.distance

theorem tails {l : Filter I} {C : ℝ} (hc : 0 ≤ C) (h : ∀ᶠ i in l, K.C i ≤ C) :
    SmallTails l (fun i => (K.product v i).law) := by
  refine ProductData.smallTails _ (pow_nonneg hc 5) (h.mono fun j hj => ?_)
  exact (K.heated v j).mono (pow_le_pow_left₀ (zero_le_one.trans (K.pos j)) hj 5)

end Inputs

/-- Apply to any fixed pair of segments from the selection in
`Runs.select`. No metric tail or midpoint hypothesis is needed. -/
theorem Compares.of_bounds {E : Experiments G γ} {x : G.Samples} {n : I → ℕ}
    {l : Filter I} {a b : Bool → γ} (h : E.Compares x n (Pair.ofLabels a b) l)
    (K : E.Inputs x n a b) {C : ℝ} (hc : 0 ≤ C) (hu : ∀ᶠ i in l, K.C i ≤ C) :
    Tendsto (fun i => K.distance false i ^ 2 - K.distance true i ^ 2) l (𝓝 0) :=
  h.gates (K.product false) (K.product true) (K.tails false hc hu) (K.tails true hc hu)

end Experiments

namespace Runs
open Adelic Thermal MeasureTheory
variable {u : Ultrafilter H}
variable (G : Runs I u) {l : Filter I} {β : ℕ → Type} [∀ r, Fintype (β r)]
    (E : ∀ r, Experiments G (β r)) (A : ∀ r, ℕ → Pair (β r)) (M : ℕ → Mesh)
    (c : ∀ r, (E r).Bounds (A r) M)

/-- Select samples once for a countable family. Each listed pair
with bounded input data then has asymptotically equal squared
midpoint distances at the two places. -/
theorem distances (hM : Exhausts M) (k : I → ℕ) (hk : Tendsto k l atTop)
    (hc : Tendsto (fun i => (G.t i).cost) l (𝓝 0))
    (hb : ∀ r, Experiment.Growth ((E r).tests (A r) M (c r)) l u G.copies (fun b => G.B b))
    (T : ∀ i, ℕ → ∀ b, Set (G.run i b).experiment.Sample) (hm : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => (G.run i b).experiment.law.real (T i j b)) (u : Filter H) (𝓝 1)) :
    ∃ (x : G.Samples) (e : ∀ i, InfinitePlace (G.K i) × InfinitePlace (G.K i)) (q : I → ℕ → ℕ),
      (∀ i n, n ≤ q i n) ∧ (∀ i, ∀ᶠ b in (u : Filter H), (G.run i b).places (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter H), x i b ∈ T i j b) ∧
      ∀ (r : ℕ) (z : I → ℕ), let n := fun i => q i (z i)
        ∀ (j : ℕ) (a b : Bool → β r), A r j = Pair.ofLabels a b →
          ∀ (K : (E r).Inputs x n a b) (C : ℝ), 0 ≤ C → (∀ᶠ i in l, K.C i ≤ C) →
            Tendsto (fun i => K.distance false i ^ 2 - K.distance true i ^ 2) l (𝓝 0) := by
  obtain ⟨x,e,q,hq,he,hT,h⟩ := G.select E A M c hM k hk hc hb T hm ht
  refine ⟨x,e,q,hq,he,hT,fun r z j a b hj K C hC hK => ?_⟩
  have hz := (h r z).2 j
  rw [hj] at hz
  exact hz.of_bounds K hC hK

end Runs
end
end ZilberPink.Spectrum.Presentation
