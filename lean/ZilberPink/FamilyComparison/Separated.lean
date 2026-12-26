import ZilberPink.FamilyComparison.Betti
import ZilberPink.HodgePatchesPropagation
import ZilberPink.LowFamilyLifting

/-!
# Testing a lift at separated conjugate parameters

Use a specified transport on a stationary marked line. The hypotheses about
analyticity, isolation and ordinary descent remain explicit.
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter PathCover Coordinates AffineLine Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily Equations.Filtered Equations.Filtered.Exceptional
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {q r : ℕ} (D : Family B q) {x : B} (V : Variation (model (D.X x).P) r)
    {S : Set (Path (D.X x).w (D.X x).w)}

def TraceJoined {x y : B} {k r : ℕ} (V : Variation (model (D.X x).P) k)
    (W : Variation (model (D.X y).P) r) : Prop :=
  Joined (⟨x, D.hodgeTrace x V⟩ : (D.sheets ℤ).Total) ⟨y, D.hodgeTrace y W⟩

theorem finite_iff_joined {x y : B} {k r : ℕ}
    {V : Variation (model (D.X x).P) k} {W : Variation (model (D.X y).P) r}
    (h : D.TraceJoined V W) : D.FiniteHodgeOrbit x V ↔ D.FiniteHodgeOrbit y W := by
  change Joined (D.mapRaw readTrace (D.hodgeSheet x V)) (D.mapRaw readTrace (D.hodgeSheet y W)) at h
  rw [D.hodge_index, D.hodge_index, Subgroup.finiteIndex_iff, Subgroup.finiteIndex_iff, D.index_joined h]

theorem near_joined (hm : D.stationary) (hs : S.Finite) (hg : Generates S) :
    ∀ᶠ y in 𝓝 x, ∀ (U : Variation (model (D.X y).P) r) (z : punctured (D.X y).P) (f),
      Transported V (D.X x).w S U z f → D.TraceJoined V U := by
  let b := D.hodgeSheet x V
  letI := Equation.path_local (D.sheets (Mat r)).covering.isLocalHomeomorph
  have hj : ∀ᶠ c in 𝓝 b, Joined b c := (IsOpen.pathComponent b).mem_nhds (Joined.refl _)
  have h := (D.sheets (Mat r)).covering.isOpenMap.image_mem_nhds (hj.and (D.near_aligned hm hs))
  filter_upwards [h] with y hy
  obtain ⟨c,⟨hj, e, he⟩, rfl⟩ := hy
  change Change (D.X x) (D.X c.proj) at e
  intro U z f hz
  obtain ⟨hz, _, _, _, _, hf⟩ := hz
  have hz' : z = (D.X c.proj).w := Subtype.ext (hz.trans (hm _ _))
  subst z
  let ρ := V.loopMatrices (classicalLine _) (D.X x).w
  let τ := U.loopMatrices (classicalLine _) (D.X c.proj).w
  have ht (g : (D.X x).G) : τ (e.loops g) = ρ g := by
    have hk : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hg];trivial
    induction hk using Submonoid.closure_induction with
    | one => rw [map_one, map_one, map_one]
    | mul g k _ _ hg hk => rw [map_mul, map_mul, map_mul, hg, hk]
    | mem g hg =>
      obtain ⟨γ, hγ, rfl⟩ := hg
      have hl : e.onPath γ = f γ := Path.ext (funext fun t => Subtype.ext ((he.2 γ hγ t).trans ((hf γ hγ).1 t).symm))
      rw [e.loops_apply, hl]
      exact (hf γ hγ).2
  have hc : D.hodgeSheet c.proj U = c := by
    refine congrArg (Sheets.Total.mk c.proj) (funext fun g => ?_)
    obtain ⟨a, rfl⟩ := e.loops.surjective g
    exact (ht a).trans (he.1 a).symm
  have hi : Joined (D.mapRaw readTrace b) (D.mapRaw readTrace c) := ⟨hj.some.map (D.continuous_mapRaw readTrace)⟩
  change Joined (D.mapRaw readTrace b) (D.mapRaw readTrace (D.hodgeSheet c.proj U))
  rwa [hc]

end
end ZilberPink.Energy.Characters.Family

/-!
## Nearby transport of a single specified character in the whole family
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter PathCover Coordinates AffineLine Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily Equations.Filtered Equations.Filtered.Exceptional
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {q r : ℕ} (D : Family B q) {x : B} (V : Variation (model (D.X x).P) r)
    {S : Set (Path (D.X x).w (D.X x).w)}

theorem near_orbit_iff (hm : D.stationary) (hs : S.Finite) (hg : Generates S) :
    ∀ᶠ y in 𝓝 x, ∀ (U : Variation (model (D.X y).P) r) (z : punctured (D.X y).P) (f),
      Transported V (D.X x).w S U z f → (D.FiniteHodgeOrbit x V ↔ D.FiniteHodgeOrbit y U) := by
  filter_upwards [D.near_joined V hm hs hg] with y hy U z f hf
  exact D.finite_iff_joined (hy U z f hf)

end
end ZilberPink.Energy.Characters.Family

/-!
## A test at separated conjugates for extension of moving Betti monodromy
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

private theorem generic_act (φ : ArithmeticAut) :
    D.T.M.arithmeticClosure {D.ht.act φ (D.T.M.value D.b)} = univ := by
  let u := D.T.M.value D.b
  let A := D.T.M.arithmeticClosure {D.ht.act φ u}
  have ha : D.ht.act φ u ∈ A := D.T.M.subset_arithmeticClosure _ (mem_singleton _)
  have hu : u ∈ A := by
    have h : D.ht.act φ '' A = A := D.ht.image_arithmeticClosure {D.ht.act φ u} φ
    obtain ⟨b, hb, he⟩ := h.symm ▸ ha
    exact (D.ht.act φ).injective he ▸ hb
  apply eq_univ_of_univ_subset
  rw [←D.generic]
  exact D.T.M.arithmeticClosure_minimal (D.ht.arithmeticClosure_defined _) (singleton_subset_iff.mpr hu)

def finiteTransport (u : Vec D.T.n) : Prop :=
  ∃ (U : Variation (model (deleted D.s u)) r) (z : punctured (deleted D.s u)) (f : Path o o → Path z z),
    Transported V o S U z f ∧ (coefficientOrbit U z).Finite

/-- Compare the trace tests when an actual transported variation
exists at the conjugate parameter. -/
theorem near_finiteTransport (hs : S.Finite) (hg : Generates S) :
    ∀ᶠ u in 𝓝 v, (∃ φ : ArithmeticAut, φ ∘ v = u) → Carries V o S (deleted D.s u) →
      (D.F.FiniteHodgeOrbit D.b V ↔ D.finiteTransport V S u) := by
  letI := D.T.smooth.2.locPathConnected_points
  have h := D.F.near_orbit_iff V D.stationary hs hg
  obtain ⟨W, hW, h⟩ := ((D.T.M.eventually_point_iff (D.T.M.value D.b) _).mp h).in_chart (D.hj _)
  filter_upwards [hW] with u hu ⟨φ, hφ⟩ ha
  let t := D.ht.act φ (D.T.M.value D.b)
  have he : D.T.M.chart D.j t = u := (D.ht.chart_act φ (D.hj _)).2.trans hφ
  have hj := h t (D.hj t) (he.symm ▸ hu)
  have hp : deleted D.s u = (D.F.X (D.T.M.point t)).P := he ▸ D.hp t
  unfold finiteTransport
  rw [hp] at ha ⊢
  have hv (U : Variation (model (D.F.X (D.T.M.point t)).P) r) (z : punctured (D.F.X (D.T.M.point t)).P) :
      D.F.FiniteHodgeOrbit (D.T.M.point t) U ↔ (coefficientOrbit U z).Finite :=
    (D.presents.finite_iff_stableBetti (D.T.M.point t) (D.generic_act φ) U (RiemannCover.mark z)).trans
      (stableBetti_iff_coefficient_orbit U z _)
  constructor
  · intro hf
    obtain ⟨U, z, f, hf'⟩ := ha
    exact ⟨U, z, f, hf',(hv U z).mp ((hj U z f hf').mp hf)⟩
  rintro ⟨U, z, f, hf', hf⟩
  exact (hj U z f hf').mpr ((hv U z).mpr hf)

variable (hs : S.Finite) (hg : Generates S) {O : Set (Vec D.T.n)}
local notation "locus₀" => markedLocus V (Plane.w (D.F.X D.b)) S (Envelope.s D)
  (D.T.M.chart D.j (D.T.M.value D.b)) O

include hs hg

/-- The orbit at the original mark can be tested at transported, separated
conjugates arbitrarily close to the original parameter. -/
theorem lift_iff_separated (hw : IsAlgebraic ℚ w) (ho : IsOpen O) (hv : v ∈ O)
    (ha : ComplexGerms.ZerosAt locus₀ v) (hi : SliceIsolation locus₀)
    (hd : descentOn V o S D.s locus₀)
    (E : V.MonodromySplit (smooth _) (RiemannCover.mark o)) :
    Nonempty (D.F.VerticalLift D.b V E) ↔
      ∃ᶠ u in 𝓝 v, u ∈ locus₀ ∧ SeparatedOn (parameterClosure v) u ∧
        (∃ φ : ArithmeticAut, φ ∘ v = u) ∧ D.finiteTransport V S u := by
  have hc : v ∈ locus₀ := marked_center hg hv (D.hp _)
  have he := (analytic_transport (D.arithmeticMark hw D.b) hs ho hc ha hi hd).2
  have h := D.near_finiteTransport V S hs hg
  rw [←D.F.finite_iff_verticalLift]
  constructor
  · intro hf
    exact (he.and_eventually h).mono fun _ ⟨⟨ha, hb, hc⟩, hh⟩ => ⟨ha, hb, hc,(hh hc ha.2.2).mp hf⟩
  intro hf
  obtain ⟨_,⟨ha, _, hc, hf⟩, hh⟩ := (hf.and_eventually h).exists
  exact (hh hc ha.2.2).mpr hf

end
end ZilberPink.Coordinates.TubeModel.Envelope
