import ZilberPink.DyadicIndexDetection
import ZilberPink.DyadicLiePowers
import ZilberPink.LieSubpower

/-!
# An exact height criterion for invariant detection

For a chosen reference polarization, the auxiliary detection
test on arithmetic subvarieties is equivalent to a single
polynomial bound on their best marked basis heights. Detection
can be realized with the full integral local group. The forward
implication bounds the height in the supplied marking. The
reverse implication works in every fixed coefficient degree.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

def GenericMark.height {Y : Subvariety X} (s : V.GenericMark z Y) : ℕ :=
  pointBasisHeight V.weight V.label s.frame

theorem detection_of_marked_height (s : ∀ i, V.GenericMark z (Z i)) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hb : Subpower I (fun i => (s i).height) u) (d : ℕ) (m : ℕ → ℕ) :
    InvariantDetection I u m (fun i => coefficientAction (PadicLie.representation (s i).dyadic) d) := by
  obtain ⟨H,hH,hh⟩ := subpower_integral_lie_basis (fun i => (s i).polarized) hu hb
  apply PadicLie.detection_of_lieBound (fun i => (s i).rational) hu hH
  refine Eventually.of_forall fun i => ?_
  obtain ⟨l,_,A,_,ha,hb'⟩ := hh i
  refine ⟨(isConnected_pointGroup _ _ (s i).polarized.basis).isPreconnected,l,A,ha,fun k a b => ?_⟩
  have he : ‖(A k a b:ℂ)‖ = ((A k a b).natAbs : ℝ) := by simp
  exact Nat.cast_le.mp (he ▸ hb' k a b)

theorem DetectedMarkings.marked_height (h : V.DetectedMarkings z I u Z)
    (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∃ s : ∀ i, V.GenericMark z (Z i), Subpower I (fun i => (s i).height) u := by
  obtain ⟨s,Γ,g,τ,m,hm,he,hd⟩ := h
  letI := g
  obtain ⟨H,hH,hb⟩ := boundedRows_of_detection hu hm hd (Eventually.of_forall fun i => (s i).rational) he
  let q := V.testDimension
  have ht : Subpower I (fun i => actionBound q (H i)) u := by
    have h₂ := subpower_const hu 2
    have hh := Subpower.add hu h₂ ((subpower_const hu (1+q)).mul hH)
    exact Subpower.add hu h₂ (((subpower_const hu (1+2*q)).mul hh).pow (3^q))
  exact ⟨s,subpower_of_le ht (hb.mono fun i hi => (s i).pointBasisHeight_le hi)⟩

def PolynomialMarkedHeight (V : Variation M r) : Prop :=
  ∃ (z : X) (N : ℕ), ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    ∃ s : V.GenericMark z Z, s.height ≤ (2 + M.chartCost Z)^N

theorem HasHeightDetection.marked_height (h : V.HasHeightDetection) : V.PolynomialMarkedHeight := by
  obtain ⟨z,h⟩ := h
  refine ⟨z,?_⟩
  by_contra! hn
  choose Z hd he using hn
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun i => (2 + M.chartCost (Z i))^i
  have hu : Tendsto u (I : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hI] with i hi
    exact (hi.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  have hc : Subpower I (M.chartCost ∘ Z) u := by
    intro k
    filter_upwards [(eventually_ge_atTop k).filter_mono hI] with i hi
    change M.chartCost (Z i)^k ≤ (2 + M.chartCost (Z i))^i
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) k).trans (Nat.pow_le_pow_right (by omega) hi)
  obtain ⟨s,hs⟩ := (h I u Z hI hu hd hc).marked_height hu
  obtain ⟨i,hi⟩ := (hs 1).exists
  rw [pow_one] at hi
  exact (he i (s i)).not_ge hi

theorem PolynomialMarkedHeight.localGroup (h : V.PolynomialMarkedHeight) : V.HasLocalGroupDetection := by
  obtain ⟨z,N,hN⟩ := h
  refine ⟨z,fun I u Z _ hu hz hc => ?_⟩
  choose s hs using fun i => hN (Z i) (hz i)
  have ht := ((subpower_const hu 2).add hu hc).pow N
  have hb := subpower_of_le ht (Eventually.of_forall hs)
  exact ⟨s,fun i => Nat.clog 2 (u i),Eventually.of_forall fun i => Nat.le_pow_clog (by decide) (u i),
    detection_of_marked_height s hu hb _ _⟩

theorem hasLocalGroupDetection_iff_marked_height (V : Variation M r) :
    V.HasLocalGroupDetection ↔ V.PolynomialMarkedHeight :=
  ⟨fun h => h.detection.marked_height, PolynomialMarkedHeight.localGroup⟩

theorem hasHeightDetection_iff_localGroup (V : Variation M r) :
    V.HasHeightDetection ↔ V.HasLocalGroupDetection :=
  ⟨fun h => h.marked_height.localGroup, HasLocalGroupDetection.detection⟩

end
end ZilberPink.Coordinates.Variation
