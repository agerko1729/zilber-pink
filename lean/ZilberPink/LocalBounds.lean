import ZilberPink.GermDimension
import ZilberPink.SpecialGerm

/-!
# Local dimension comparisons at an isolated orbit (§9.2)

We specify the properties needed of an analytic branch through a
point of a special subvariety. The filter of the branch refines the
Zariski neighborhoods. Thus orbit containment off an exceptional
closed set gives reverse containment of vanishing ideals there.

Constructing the local rings, comparing their Krull dimensions with
source dimensions, pulling back local orbit equations, and proving
the regular fiber estimates and upper semicontinuity are geometric
inputs. The branch of the larger subvariety may be singular at the
chosen point.
-/

namespace ZilberPink

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X]

namespace Germs

/-- The properties of a ring of analytic germs needed for the local
comparisons. The auxiliary space carries the classical topology on
the branch, while the topology on `X` is Zariski. -/
structure Branch (Y : Subvariety X) (x : X) where
  E : Type
  [top : TopologicalSpace E]
  o : E
  b : E → X
  center : b o = x
  l : Filter X
  classicalNear : Filter.map b (𝓝 o) = l
  zariskiNear : l ≤ 𝓝 x
  lands : ∀ᶠ y in l, y ∈ (Y : Set X)
  R : Type
  [ring : CommRing R]
  [noetherian : IsNoetherianRing R]
  ev : R → X → ℂ
  I : Set X → Ideal R
  vanishes : ∀ S f, f ∈ I S ↔ ∀ᶠ y in l, y ∈ S → ev f y = 0
  dim : ringKrullDim R = (Order.height Y).toNat

attribute [instance] Branch.top Branch.ring Branch.noetherian

variable {Y : Subvariety X} {x : X} (B : Branch Y x) {S T : Set X}

theorem Branch.ideal_le (h : ∀ᶠ y in B.l, y ∈ S → y ∈ T) : B.I T ≤ B.I S := by
  intro f hf
  apply (B.vanishes S f).2
  filter_upwards [h, (B.vanishes T f).1 hf] with y hy hz
  exact fun hs => hz (hy hs)

theorem Branch.ideal_inter (h : ∀ᶠ y in B.l, y ∈ S → y ∈ T) : B.I S = B.I (S ∩ T) := by
  apply le_antisymm
  · exact B.ideal_le (Eventually.of_forall fun _ hy => hy.1)
  · exact B.ideal_le (h.mono fun _ hy hs => ⟨hs, hy hs⟩)

end Germs

namespace Coordinates.Variation

variable [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {Z Y : Subvariety X} {i x : X}

/-- Local geometric inputs for comparing a special subvariety with
an ambient branch. All dimensions of quotient rings are finite. -/
structure LocalBounds (Z Y : Subvariety X) (i x : X) where
  B : Germs.Branch Y x
  dimZ : ringKrullDim (B.R ⧸ B.I (Z : Set X)) = (Order.height Z).toNat
  /-- Local equations whose common zero germ lies in the inverse
  image of the complex flag orbit. -/
  equations : Finset B.R
  jacobson : (equations : Set B.R) ⊆ Ring.jacobson B.R
  orbit : B.I (V.flagOrbit i x) ≤ (Ideal.span (equations : Set B.R)).radical
  count : (equations.card : ℤ) ≤ V.data.a Y - V.pointOrbitRank x
  /-- Local dimension of the period fiber on the branch. -/
  D : B.E → ℤ
  usc : UpperSemicontinuousAt D B.o
  regular : Set B.E
  accumulates : B.o ∈ closure regular
  regularY : ∀ t ∈ regular, B.b t ∈ (Y : Set X) ∧ sdim Y - V.data.p Y ≤ D t
  dimFiber : ∃ m : ℕ, ringKrullDim (B.R ⧸ B.I (V.flagFiber i x)) = m ∧ D B.o = m
  /-- At a regular point of maximal period rank on Z, intersecting
  the fiber with Z gives this upper bound. -/
  regularZ : ∃ m : ℕ, ringKrullDim (B.R ⧸ B.I (V.flagFiber i x ∩ (Z : Set X))) = m ∧
    (m : ℤ) ≤ sdim Z - V.data.p Z

theorem orbit_eventually_mem (hx : V.Isolated Z i x) (B : Germs.Branch Y x) :
    ∀ᶠ y in B.l, y ∈ V.flagOrbit i x → y ∈ (Z : Set X) := by
  obtain ⟨A, hA, ha, horb⟩ := hx.2.2.2.2
  have hh : ∀ᶠ y in B.l, y ∉ A := B.zariskiNear (hA.isOpen_compl.mem_nhds ha)
  exact hh.mono fun _ hy ho => (horb ho).resolve_right hy

theorem fiber_ideal_eq (hx : V.Isolated Z i x) (B : Germs.Branch Y x) :
    B.I (V.flagFiber i x) = B.I (V.flagFiber i x ∩ (Z : Set X)) :=
  B.ideal_inter ((V.orbit_eventually_mem hx B).mono fun _ hy h => hy (V.fiber_le_orbit hx.2.1 h))

theorem codim_of_isolated (hx : V.Isolated Z i x) (L : V.LocalBounds Z Y i x) :
    sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
  have horb := L.B.ideal_le (V.orbit_eventually_mem hx L.B)
  have h := Germs.equation_bound L.equations L.jacobson _ (horb.trans L.orbit)
    L.B.dim.ge L.dimZ.le
  have hc := L.count
  rw [hx.2.2.2.1] at hc
  unfold sdim
  omega

theorem fiber_of_isolated (hx : V.Isolated Z i x) (L : V.LocalBounds Z Y i x) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z := by
  obtain ⟨m, hm, hd⟩ := L.dimFiber
  obtain ⟨k, hk, hle⟩ := L.regularZ
  rw [V.fiber_ideal_eq hx L.B, hk] at hm
  have he : k = m := by exact_mod_cast hm
  apply Germs.fiber_bound L.D L.accumulates L.usc (fun t ht => (L.regularY t ht).2)
  rwa [hd, ← he]

/-- One relatively open piece per nested special pair suffices.
The branch data are only needed at points of maximal group dimension
on that piece, in any marking containing the point. -/
def HasLocalBounds : Prop :=
  ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z ≤ Y →
    ∃ (C : ConnectedPlotCover (Z : Set X)) (j : C.index) (O : Set (C.chart j).U),
      C.Analytic M ∧ IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O,
        V.dimPointLie ((C.chart j).f t) = V.data.g Z →
        ∀ i, (C.chart j).f t ∈ V.patch i → Nonempty (V.LocalBounds Z Y i ((C.chart j).f t))

/-- Analytic covers give equality of the orbit dimensions when the group
dimensions agree. Algebraicity and the local data yield the two dimension
inequalities of Lemma 9.2 at a common point of each nested pair. -/
theorem geometry_of_localBounds (hcover : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hV : V.ClosedTransported) (hlocal : V.HasLocalBounds) : Geometry V := by
  have h (Z Y : Subvariety X) (hs : Z ∈ V.data.special) (hle : Z ≤ Y) :
      sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧
      sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
    obtain ⟨C, j, O, ha, ho, hne, hL⟩ := hlocal Z Y hs hle
    obtain ⟨t, ⟨i, hx⟩, ht⟩ := (V.dense_isolated hs hV C ha j).exists_mem_open ho hne
    obtain ⟨L⟩ := hL t ht hx.2.2.1 i hx.2.1
    exact ⟨V.fiber_of_isolated hx L, V.codim_of_isolated hx L⟩
  exact V.geometry_of_covers hcover (fun Z Y hs hle => (h Z Y hs hle).1)
    (fun Z Y hs hle => (h Z Y hs hle).2)

end Coordinates.Variation
end ZilberPink
