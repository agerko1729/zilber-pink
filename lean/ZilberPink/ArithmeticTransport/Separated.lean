import ZilberPink.ArithmeticTransport.Specialization
import ZilberPink.FamilyComparison.Separated

/-!
# The full marked orbit at separated parameters

Analyticity, slice isolation and unfiltered descent give an algebraic
specialization. The weakened trace test uses the three-point hypothesis.
-/

namespace ZilberPink.Coordinates.TubeModel.Envelope
open Set Function Filter PathCover AffineLine RiemannCover Energy.Characters
open Fuchsian.Infinitesimal Equations Equations.Filtered Equations.Filtered.Exceptional
open Equations.ProjectionPatches Separation
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) {r : ℕ}
local notation "v" => D.T.M.chart D.j (D.T.M.value D.b)
local notation "o" => Plane.w (D.F.X D.b)
variable (V : Variation (model (D.F.X D.b).P) r) (S : Set (Path (D.F.X D.b).w (D.F.X D.b).w))

variable (hs : S.Finite) (hg : Generates S) {O : Set (Vec D.T.n)}
local notation "locus₀" => markedLocus V (Plane.w (D.F.X D.b)) S (Envelope.s D)
  (D.T.M.chart D.j (D.T.M.value D.b)) O

include hs hg

theorem joined_algebraic (hw : IsAlgebraic ℚ w) (ho : IsOpen O) (hv : v ∈ O)
    (ha : ComplexGerms.ZerosAt locus₀ v) (hi : SliceIsolation locus₀)
    (hd : descentOn V o S D.s locus₀) :
    ∃ (y : D.T.M.Points) (U : Variation (model (D.F.X y).P) r),
      (∀ t ∈ (D.F.X y).P, IsAlgebraic ℚ t) ∧ D.F.TraceJoined U V := by
  letI := D.T.smooth.2.locPathConnected_points
  have hc : v ∈ locus₀ := marked_center hg hv (D.hp _)
  have he := (analytic_transport (D.arithmeticMark hw D.b) hs ho hc ha hi hd).1
  have h := D.F.near_joined V D.stationary hs hg
  obtain ⟨W, hW, h⟩ := ((D.T.M.eventually_point_iff (D.T.M.value D.b) _).mp h).in_chart (D.hj _)
  have hT : Chow.DefinedOverAlgebraics D.T.M.chow univ :=
    D.generic ▸ D.ht.arithmeticClosure_defined {D.T.M.value D.b}
  have hk := D.ht.eventually_chart_of_specializes hT (mem_univ (D.T.M.value D.b)) (D.hj _)
  obtain ⟨u,⟨hu, hQ⟩, hw', hk⟩ := (he.and_eventually (inter_mem hW hk)).exists
  obtain ⟨x, _, hj, hx⟩ := hk (mem_parameterClosure.mp hu.2.1)
  have hp : deleted D.s u = (D.F.X (D.T.M.point x)).P := hx ▸ D.hp x
  have hs' := hu.2.2
  rw [hp] at hs'
  obtain ⟨U, z, f, hf⟩ := hs'
  refine ⟨_, U, ?_,(h x hj (hx.symm ▸ hw') U z f hf).symm⟩
  rw [←hp]
  rintro _ ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact hQ _

end
end ZilberPink.Coordinates.TubeModel.Envelope

/-!
## Actual nearby algebraic fibers with joined traces
-/

namespace ZilberPink.Coordinates.TubeModel.Envelope
open Set Function Filter PathCover AffineLine RiemannCover Energy.Characters
open Fuchsian.Infinitesimal Equations Equations.Filtered Equations.Filtered.Exceptional
open Equations.ProjectionPatches Separation
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) {r : ℕ}
local notation "v" => D.T.M.chart D.j (D.T.M.value D.b)
local notation "o" => Plane.w (D.F.X D.b)
variable (V : Variation (model (D.F.X D.b).P) r) (S : Set (Path (D.F.X D.b).w (D.F.X D.b).w))

variable (hs : S.Finite) (hg : Generates S) {O : Set (Vec D.T.n)}
local notation "locus₀" => markedLocus V (Plane.w (D.F.X D.b)) S (Envelope.s D)
  (D.T.M.chart D.j (D.T.M.value D.b)) O

include hs hg

/-- For close generic parameters only transport of the specified
variation on a finite set of generating loops is needed. -/
theorem near_full_iff (hw : IsAlgebraic ℚ w) :
    ∀ᶠ y in 𝓝 D.b, D.T.M.arithmeticClosure {D.T.M.value y} = univ →
      ∀ (U : Variation (model (D.F.X y).P) r) (z : punctured (D.F.X y).P) (f),
        Transported V o S U z f → (FullOrbit V (RiemannCover.mark o) ↔ FullOrbit U (RiemannCover.mark z)) := by
  letI := D.T.smooth.2.locPathConnected_points
  filter_upwards [D.F.near_joined V D.stationary hs hg] with y hy hj U z f hf
  have h := hy U z f hf
  have he : z = (D.F.X y).w := Subtype.ext (hf.1.trans (D.stationary _ _))
  subst z
  let L := D.chartFamily hw
  have h₁ := L.specialize_iff D.hj hj h
  have h₂ := L.specialize_iff D.hj D.generic (V := U) (W := V) h.symm
  exact ⟨fun h => (h₂.mp h).2, fun h => (h₁.mp h).2⟩

/-- The three-point arithmetic input controls the specialization.
Only the geometric orbit remains in the test at a separated parameter. -/
theorem full_iff_separated {t : Space Fricke.points} {ht : IsAlgebraic ℚ (planePoint t).val}
    (h : ThreePointReturns ht) (hw : IsAlgebraic ℚ w) (ho : IsOpen O) (hv : v ∈ O)
    (ha : ComplexGerms.ZerosAt locus₀ v) (hi : SliceIsolation locus₀)
    (hd : descentOn V o S D.s locus₀) :
    FullOrbit V (RiemannCover.mark o) ↔
      ∃ᶠ u in 𝓝 v, u ∈ locus₀ ∧ SeparatedOn (parameterClosure v) u ∧
        (∃ φ : ArithmeticAut, φ ∘ v = u) ∧ D.finiteTransport V S u := by
  obtain ⟨y, U, hp, hj⟩ := D.joined_algebraic V S hs hg hw ho hv ha hi hd
  have hU := h.full hp U (RiemannCover.mark (D.F.X y).w)
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth _) (RiemannCover.mark o)
  rw [(D.chartFamily hw).specialize_iff D.hj D.generic hj, iff_true_intro hU, and_true,
    D.F.finite_iff_verticalLift D.b V E, D.lift_iff_separated V S hs hg hw ho hv ha hi hd E]

end
end ZilberPink.Coordinates.TubeModel.Envelope
