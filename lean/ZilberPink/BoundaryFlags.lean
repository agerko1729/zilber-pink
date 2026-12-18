import ZilberPink.BoundaryAlgebraicity
import ZilberPink.ChosenPolarization
import ZilberPink.PolarizedCopies

/-!
# Algebraicity when polarized flags extend locally at the boundary

Near each omitted point approached by the base, assume a
holomorphic filtration frame with polarizable central flag.
At nearby base points it must display the given filtration up
to an integral isometry. These isometries can vary independently.

For a fixed integral tensor, this gives local analytic equations
for the orbit locus after adjoining the excluded cone. The
boundary criterion proves algebraicity without extending the
variation or its local system. Existence of the polarized
boundary frames is an extra hypothesis.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.ConePresentation

open ComplexGerms Filter Set
open scoped Topology

/-- A test agreeing with a locus on all nearby representatives
gives equations after adjoining the excluded cone. -/
theorem zerosAt_filled_of_test {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (P : M.ConePresentation) {A : Set X} {S : Set (Vec n)} {b : Vec n} (hn : b ≠ 0) (hS : ZerosAt S b)
    (ht : ∀ᶠ z in 𝓝 b, ∀ (x : X) (c : ℂ), c ≠ 0 → z = c • M.rep x → (x ∈ A ↔ z ∈ S)) :
    ZerosAt (P.filled A) b := by
  apply (((P.algebraicC.zerosAt b).inter hS).union (P.algebraicD.zerosAt b)).congr
  filter_upwards [ht, eventually_ne_nhds hn] with z heq hne
  constructor
  · rintro (⟨hc, hs⟩ | hd)
    · by_cases hd : z ∈ P.D
      · exact Or.inr hd
      obtain ⟨x, c, hcn, h⟩ := (P.model z hne).mp ⟨hc, hd⟩
      exact Or.inl (Or.inr ⟨x, (heq x c hcn h).mpr hs, c, hcn, h⟩)
    · exact Or.inr hd
  · rintro (h | hd)
    · refine Or.inl ⟨(P.cone_subset h hne).1, ?_⟩
      obtain ⟨x, hx, c, hc, h⟩ := h.resolve_left hne
      exact (heq x c hc h).mp hx
    · exact Or.inr hd

end ZilberPink.Coordinates.ProjectiveModel.ConePresentation

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {b : Vec n} {v : Word r m k → ℂ}

/-- A holomorphic frame germ in ambient cone coordinates.
Its central flag admits a polarized splitting. The integral
isometries at nearby model points need no mutual compatibility. -/
def ExtendsFlagsAt (b : Vec n) : Prop :=
  ∃ (Q : Matrix (Fin r) (Fin r) ℚ) (F : Vec n → Mat r),
    (∀ i j, AnalyticAt ℂ (fun z => F z i j) b) ∧ F b ∈ polarizedFrames V.weight V.label Q ∧
    ∀ᶠ z in 𝓝 b, ∀ (x : X) (c : ℂ), c ≠ 0 → z = c • M.rep x →
      (integralFlagTransports V.label (V.Q x) Q (V.H x x) (F z)).Nonempty

/-- An extension in any standard projective chart gives the
required germ on the cone. -/
theorem extendsFlagsAt_of_chart {j : Fin n} (hj : b j ≠ 0)
    {Q : Matrix (Fin r) (Fin r) ℚ} {F : Vec n → Mat r}
    (ha : ∀ i l, AnalyticAt ℂ (fun z => F z i l) (fun i => b i / b j))
    (hp : F (fun i => b i / b j) ∈ polarizedFrames V.weight V.label Q)
    (he : ∀ᶠ u in 𝓝 (fun i => b i / b j), ∀ x, M.rep x j ≠ 0 → M.chart j x = u →
      (integralFlagTransports V.label (V.Q x) Q (V.H x x) (F u)).Nonempty) :
    V.ExtendsFlagsAt b := by
  let q := fun z : Vec n => fun l => z l / z j
  have hq : AnalyticAt ℂ q b := analyticAt_pi_iff.mpr fun l =>
    (analyticAt_pi_iff.mp analyticAt_id l).div (analyticAt_pi_iff.mp analyticAt_id j) hj
  refine ⟨Q, F ∘ q, fun i l => (ha i l).comp_of_eq hq rfl, hp, ?_⟩
  filter_upwards [hq.continuousAt.eventually he, (continuous_apply j).continuousAt.eventually_ne hj]
    with z hz hj' x c hc h
  subst z
  exact hz x (right_ne_zero_of_mul hj') (funext fun _ => (mul_div_mul_left _ _ hc).symm)

/-- Constant variations satisfy the condition on any model. -/
theorem extendsFlagsAt_constant {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (h : Polarized w a Q B) :
    (constantVariation M w a Q B h).ExtendsFlagsAt b := by
  let W := constantVariation M w a Q B h
  refine ⟨Q, fun _ => B, fun _ _ => analyticAt_const, h.mem_polarizedFrames,
    Eventually.of_forall fun _ x _ _ _ => ?_⟩
  have hx := W.covers x
  exact ⟨W.transition hx hx, W.transition_integral hx hx, W.isometry _ _ _ hx hx, W.transition_step hx hx⟩

/-- The orbit of any integral tensor has local equations on
the base, including for tensors not balanced at the reference. -/
theorem analytic_orbitLocus (i : X) (hv : IntegralVec v) : M.PlotAnalyticSet (V.orbitLocus i v) := by
  intro d f hf
  let j := f 0
  have hj := V.covers j
  have hp := hf.eventually_of_near (V.openPatch j _ hj)
  obtain ⟨F, hF⟩ := V.transversality j d f hf hp
  have h₀ : F 0 ∈ polarizedFrames V.weight V.label (V.Q j) :=
    ⟨hF.flags.self_of_nhds.1, V.H j j, V.polarized _ _ hj, hF.flags.self_of_nhds.2⟩
  obtain ⟨S, hS, he⟩ := exists_copy_equations hF.analytic h₀ (V.Q i) hv
  change ZerosAt (f ⁻¹' V.orbitLocus i v) 0
  apply hS.congr
  filter_upwards [he, hp, hF.flags] with t ht hj' hflag
  exact (ht _ (V.polarized j _ hj') hflag.2).trans (V.mem_orbitLocus_iff hj').symm

/-- Near the boundary, integral isometries transfer the orbit
test to the one fixed form of the extending filtration. -/
theorem zerosAt_filled_orbitLocus (P : M.ConePresentation) (i : X) (hv : IntegralVec v)
    (hn : b ≠ 0) (hb : V.ExtendsFlagsAt b) : ZerosAt (P.filled (V.orbitLocus i v)) b := by
  obtain ⟨Q, F, ha, hp, he⟩ := hb
  obtain ⟨S, hS, ht⟩ := exists_copy_equations ha hp (V.Q i) hv
  obtain ⟨_, H₀, h₀, _⟩ := hp
  apply P.zerosAt_filled_of_test hn hS
  filter_upwards [he, ht] with z hz htest x c hc h
  obtain ⟨e, hi, hpair, hf⟩ := hz x c hc h
  have hB := V.polarized _ _ (V.covers x)
  have hD := hB.of_rational_isometry h₀ e hpair
  have hs (p : ℤ) : step V.label (F z) p = step V.label (e.l * V.H x x) p :=
    (hf p).symm.trans (columnSpace_mul _ _ _).symm
  rw [V.mem_orbitLocus_iff (V.covers x), htest _ hD hs]
  exact balanced_copy_iff_of_isometry hB.basis hD.basis e hi hpair
    (fun _ => (columnSpace_mul _ _ _).symm)

/-- Only boundary points approached by this particular orbit
locus need an extension. -/
theorem isClosed_orbitLocus_of_boundaryFlags (hs : M.SmoothOfDim d) (P : M.ConePresentation)
    (i : X) (hv : IntegralVec v)
    (he : ∀ b ∈ P.boundary ∩ closure (M.coneOf (V.orbitLocus i v)), V.ExtendsFlagsAt b) :
    IsClosed (V.orbitLocus i v) :=
  (ProjectiveModel.PlotAnalyticSet.isClosed_iff_boundary (V.analytic_orbitLocus i hv) hs P).mpr
    fun b hb => V.zerosAt_filled_orbitLocus P i hv hb.1.2 (he b hb)

theorem closedTensorOrbits_of_boundaryFlags (hs : M.SmoothOfDim d) (P : M.ConePresentation)
    (he : ∀ b ∈ P.boundary ∩ closure M.repCone, V.ExtendsFlagsAt b) : V.ClosedTensorOrbits := by
  intro i _ _ m k v hv _ _
  exact V.isClosed_orbitLocus_of_boundaryFlags hs P i hv
    (fun b hb => he b ⟨hb.1, closure_mono (M.coneOf_subset_repCone _) hb.2⟩)

theorem closedTransported_of_boundaryFlags (hs : M.SmoothOfDim d) (P : M.ConePresentation)
    (he : ∀ b ∈ P.boundary ∩ closure M.repCone, V.ExtendsFlagsAt b) : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundaryFlags hs P he)

end ZilberPink.Coordinates.Variation
