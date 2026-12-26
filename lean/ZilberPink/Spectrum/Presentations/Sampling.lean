import ZilberPink.Spectrum.Presentations.EndpointControl
import ZilberPink.Spectrum.Presentations.SamplePanel

/-!
# Selecting both places for all midpoint experiments

The index n labels a number of replicas. At each outer index
the selection keeps unboundedly many such indices. After
selection one may choose any of those indices, even as a
function of the outer parameter. No uniform inner threshold
in n is used. See Appendix A.2–A.3 of the manuscript.
-/

namespace ZilberPink.Spectrum.Presentation
open NumberField Adelic Thermal Filter Transport MeasureTheory
open scoped Topology
noncomputable section

variable {I H : Type*} {γ : Type} [Fintype γ] {u : Ultrafilter H}

/-- The coefficient field is fixed in the inner limit.
The sampled place and evaluation are shared by all replicas. -/
structure Runs (I : Type*) (u : Ultrafilter H) where
  K : I → Type
  [field : ∀ i, Field (K i)]
  [number : ∀ i, NumberField (K i)]
  [weights : ∀ i, Scaling (K i)]
  [complex : ∀ i, IsTotallyComplex (K i)]
  t : I → Scale
  copies : ℕ → ℝ
  hn : ∀ n, 0 < copies n
  B : H → ℕ
  grows : Tendsto B (u : Filter H) atTop
  run : ∀ i b, MatrixRun (K i) (t i) (B b)

attribute [instance] Runs.field Runs.number Runs.weights Runs.complex

abbrev Runs.Samples (G : Runs I u) := ∀ i b, (G.run i b).experiment.Sample

/-- A finite catalogue with its own layouts and signal unit.
Countably many such catalogues can share the sampling law. -/
structure Experiments (G : Runs I u) (γ : Type) [Fintype γ] where
  R : I → ℝ
  pos : ∀ i, 0 < R i
  S : ∀ i, ℕ → H → Layout (G.K i) γ
  small : ∀ i n, Layout.Small u G.B (S i n)

namespace Experiments
variable {G : Runs I u} (E : Experiments G γ)

def panel (x : G.Samples) (s : Bool) (n : I → ℕ) (i : I) :=
  Layout.panel (E.S i (n i)) (G.run i) G.grows (E.small i (n i)) (G.hn (n i)) (E.pos i)
    (fun b => if s then (x i b).2.val else (x i b).1.val)

variable (A : ℕ → Pair γ) (M : ℕ → Mesh)
abbrev Bounds := ∀ i j n b, (E.S i n b).Budget (queries A M j)

def row (c : E.Bounds A M) (i : I) (j n : ℕ) (b : H) : ScoredMatrix (G.K i) :=
  (E.S i n b).test (queries A M j) (c i j n b) (E.R i)

variable {l : Filter I} (c : E.Bounds A M)

abbrev tests := MatrixRun.readings G.run (E.row A M c) G.hn (fun i _ => E.R i) (fun i _ => E.pos i)

/-- Comparison for a single experiment in the two selected completions.
The distances are in signal units. -/
def Compares (x : G.Samples) (n : I → ℕ) (a : Pair γ) (l : Filter I) : Prop :=
  ∀ (P : ∀ i, Endpoints a (E.panel x false n i))
    (Q : ∀ i, Endpoints a (E.panel x true n i)), Tight l P → Tight l Q →
      Tendsto (fun i => (P i).distance^2 - (Q i).distance^2) l (𝓝 0)

/-- Bounds on the original rows give both completions and control
the tails of their midpoint laws. Equality of the two spectator
corrections is still an input. No convergence of the correction
itself is required. -/
theorem Compares.unpad {E : Experiments G γ} {x : G.Samples} {n : I → ℕ} {a : Pair γ}
    (h : E.Compares x n a l)
    (P : EndpointControl a (E.panel x false n) l) (Q : EndpointControl a (E.panel x true n) l)
    {v w r : I → ℝ}
    (hp : ∀ᶠ i in l, (P.ends i).distance^2 = v i^2 + r i)
    (hq : ∀ᶠ i in l, (Q.ends i).distance^2 = w i^2 + r i) :
    Tendsto (fun i => v i^2 - w i^2) l (𝓝 0) := by
  refine (h P.ends Q.ends P.tight Q.tight).congr' ?_
  filter_upwards [hp,hq] with i hi hj
  rw [hi,hj,add_sub_add_right_eq_sub]

private theorem agreement {x : G.Samples} {n m : I → ℕ} (hm : Tendsto m l atTop)
    (f : ℕ → ℕ) (h : ∀ i j, f j < m i → ∀ᶠ b in (u : Filter H), (E.tests A M c i j (n i) b).error (x i b) <
      1/((m i : ℝ)+1)) :
    Agreement A M l (E.panel x false n) (E.panel x true n) := by
  intro j
  have hh : Tendsto (fun i => 1/((m i : ℝ)+1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_curry_iff.mpr ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (f j)),hh.eventually (gt_mem_nhds he)] with i hi he'
  filter_upwards [h i j hi] with b hb
  simp only [Real.dist_eq,sub_zero,panel,Layout.panel_price,Bool.false_eq_true,↓reduceIte]
  exact ((E.S i (n i) b).difference _ (G.run i b) (G.hn _) (E.pos i) (c i j (n i) b)
    (x i b)).trans_lt (hb.trans he')

end Experiments

namespace Runs
variable (G : Runs I u) {l : Filter I} {β : ℕ → Type} [∀ r, Fintype (β r)]
    (E : ∀ r, Experiments G (β r)) (A : ∀ r, ℕ → Pair (β r)) (M : ℕ → Mesh)
    (c : ∀ r, (E r).Bounds (A r) M)

/-- Choose the places, samples and successful indices once, even if
the catalogue, layout and signal unit vary between experiments. -/
theorem select (hM : Exhausts M) (k : I → ℕ) (hk : Tendsto k l atTop)
    (hc : Tendsto (fun i => (G.t i).cost) l (𝓝 0))
    (hb : ∀ r, Experiment.Growth ((E r).tests (A r) M (c r)) l u G.copies (fun b => G.B b))
    (T : ∀ i, ℕ → ∀ b, Set (G.run i b).experiment.Sample) (hm : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => (G.run i b).experiment.law.real (T i j b)) (u : Filter H) (𝓝 1)) :
    ∃ (x : G.Samples) (e : ∀ i, InfinitePlace (G.K i) × InfinitePlace (G.K i)) (q : I → ℕ → ℕ),
      (∀ i n, n ≤ q i n) ∧ (∀ i, ∀ᶠ b in (u : Filter H), (G.run i b).places (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter H), x i b ∈ T i j b) ∧
      ∀ (r : ℕ) (z : I → ℕ), let n := fun i => q i (z i)
        Agreement (A r) M l ((E r).panel x false n) ((E r).panel x true n) ∧
          ∀ a, (E r).Compares x n (A r a) l := by
  let F := fun i (j : ℕ) => (E j.unpair.1).tests (A j.unpair.1) M (c j.unpair.1) i j.unpair.2
  have hf : Experiment.Growth F l u G.copies (fun b => G.B b) := fun j => hb j.unpair.1 j.unpair.2
  obtain ⟨x,e,q,m,hm',hq,he,hT,h⟩ := Experiment.select_of_growth F G.hn G.B G.grows k hk
    hc hf T hm ht (fun i b => (G.run i b).places)
  refine ⟨x,e,q,hq,he,hT,fun r z => ?_⟩
  let n := fun i => q i (z i)
  have h' : Agreement (A r) M l ((E r).panel x false n) ((E r).panel x true n) := by
    apply (E r).agreement (A r) M (c r) hm' (Nat.pair r)
    intro i j hj
    filter_upwards [h i (z i)] with b hu
    have hq' := congrArg (fun w : ℕ × ℕ =>
      ((E w.1).tests (A w.1) M (c w.1) i w.2 (n i) b).error (x i b)) (Nat.unpair_pair r j)
    exact hq'.symm.trans_lt (hu (Nat.pair r j) hj)
  exact ⟨h',fun _ P Q => h'.distance P Q hM⟩

end Runs
end
end ZilberPink.Spectrum.Presentation
