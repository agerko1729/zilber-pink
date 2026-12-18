import ZilberPink.FlagOrbit
import ZilberPink.Continuation
import ZilberPink.ProjectiveTopology

/-!
# The bounded Hodge locus and special germs (§9.2)

We allow integral isometries between flat markings. For each fixed
point group we ask that the transported containment locus be Zariski
closed. This is a geometric hypothesis. In particular no algebraicity
theorem for Hodge loci is being invoked as a Lean axiom.
-/

namespace ZilberPink.Coordinates

open Set Module TopologicalSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

/-- Both matrices are integral, so the two lattices are isomorphic. -/
def RationalChange.integral (e : RationalChange r) : Prop :=
  (∀ i j, ∃ t : ℤ, (t : ℂ) = e.l i j) ∧ (∀ i j, ∃ t : ℤ, (t : ℂ) = e.v i j)

namespace Variation

variable (V : Variation M r) {G : Set (Mat r)} {i x : X}

/-- Point group in a specified marking. -/
def markedGroup (i x : X) := pointGroup V.weight V.label (V.H i x)

theorem markedGroup_rational (hx : x ∈ V.patch i) : RationalGroup (V.markedGroup i x) :=
  rational_pointGroup _ _ _ (V.polarized i x hx).basis

/-- Test containment in a *fixed* rational group up to an integral
isometry into the given reference marking. -/
def transported (i : X) (G : Set (Mat r)) : Set X :=
  {x | ∃ j, x ∈ V.patch j ∧ ∃ e : RationalChange r, e.integral ∧
    (∀ v u, pairing (V.Q i) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q j) v u) ∧
    MapsTo e.act (V.markedGroup j x) G}

/-- A sufficient algebraicity hypothesis, restricted to point groups. -/
def ClosedTransported : Prop :=
  ∀ i x, x ∈ V.patch i → IsClosed (V.transported i (V.markedGroup i x))

theorem mem_transported (hx : x ∈ V.patch i) (h : V.markedGroup i x ⊆ G) :
    x ∈ V.transported i G := by
  let e := V.transition hx hx
  have hl : e.l = 1 := by simp [e, transition, V.id_change i x hx]
  have hv : e.v = 1 := hl
  refine ⟨i, hx, e, ?_, ?_, ?_⟩
  · exact ⟨fun k t => ⟨V.change i i x k t, rfl⟩, fun k t => ⟨V.change i i x k t, rfl⟩⟩
  · simp [hl]
  · intro T ht
    simpa only [RationalChange.act, hl, hv, one_mul, mul_one] using h ht

theorem transported_rank (hG : RationalGroup G) (h : x ∈ V.transported i G) :
    V.dimPointLie x ≤ finrank ℂ (lieSpace hG) := by
  obtain ⟨j, hj, e, _, _, he⟩ := h
  change finrank ℂ (V.pointLieSpace x) ≤ _
  rw [V.chart_finrank hj]
  unfold chartLieSpace
  rw [← groupRank_eq_finrank, ← groupRank_eq_finrank]
  exact maxRank_mono (fun _ hk => e.independentMod_map (e.maps_lie he)
    (by rintro _ rfl; simp [RationalChange.act]) hk)

/-- Preimage in a marking of the complex orbit of the entire flag. -/
def flagOrbit (i x : X) : Set X :=
  {y | y ∈ V.patch i ∧ ∃ T ∈ V.markedGroup i x,
    ∀ p, T.mulVec '' step V.label (V.H i x) p = step V.label (V.H i y) p}

def flagFiber (i x : X) : Set X :=
  {y | y ∈ V.patch i ∧ ∀ p, step V.label (V.H i x) p = step V.label (V.H i y) p}

theorem fiber_le_orbit (hx : x ∈ V.patch i) : V.flagFiber i x ⊆ V.flagOrbit i x := by
  rintro y ⟨hy, he⟩
  refine ⟨hy, 1, (V.markedGroup_rational hx).one_mem, fun p => ?_⟩
  simpa using he p

theorem orbit_le_transported (hx : x ∈ V.patch i) :
    V.flagOrbit i x ⊆ V.transported i (V.markedGroup i x) := by
  rintro y ⟨hy, T, hT, hf⟩
  exact V.mem_transported hy (pointGroup_le_of_flag_orbit (V.markedGroup_rational hx)
    (V.polarized i x hx) (V.polarized i y hy) (torus_le_pointGroup _ _ _) hT hf)

end Variation
end ZilberPink.Coordinates
