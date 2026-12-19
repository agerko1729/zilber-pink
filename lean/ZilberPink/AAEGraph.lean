import ZilberPink.AAETangent
import ZilberPink.ZLInput

/-!
# Dominance over the arithmetic component of the base

The prime at the projected tuple agrees with the actual affine
chart ideal of the component. Sections and tangent lifts are
centered at the projection of the representative with gap.
-/

namespace ZilberPink.Coordinates

open Filter Precision MvPolynomial PrimeChart
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r m : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z : ℕ → Subvariety X} {x : ℕ → X} {z : ℕ → Vec m}

namespace ProjectiveModel.BaseLocus

variable (B : BaseLocus (M := M) L u j Z x)

theorem prime_ideal_eq_of_mem
    (hmemb : ∀ᶠ a in (L : Filter ℕ), x a ∈ (Z a : Set X) ∧ M.rep (x a) j ≠ 0)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    ∀ᶠ a in (L : Filter ℕ), (B.N.prime a).asIdeal = M.chartIdeal j (B.Y a : Set X) := by
  filter_upwards [hmemb,B.contains,B.component,B.component_germ_of_mem hmemb hu hM,B.N.system.zero]
    with a hx hle hcomp hc hz
  let C := B.N.chart a
  apply le_antisymm
  · intro p hp
    apply (M.mem_chartIdeal _ _ _).mpr
    refine M.subset_closed_of_near (M.isClosed_chart_equation j p) (hle hx.1)
      ⟨j,hx.2,_,(C.mem_prime p).mp hp,fun y hy hw hy' _ => ?_⟩
    have he := (B.N.equations_iff a _).mp (hcomp.1 hy' hy)
    exact hw (fun i hi => sub_eq_zero.mpr ((he i hi).trans (hz i hi).symm))
  intro p hp
  apply (C.mem_prime p).mpr
  filter_upwards [hc p hp] with w hw he
  exact hw (fun i hi => (sub_eq_zero.mp (he i hi)).trans (hz i hi))

theorem prime_ideal_eq (h : M.BaseSamples L u g j Z x)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    ∀ᶠ a in (L : Filter ℕ), (B.N.prime a).asIdeal = M.chartIdeal j (B.Y a : Set X) :=
  B.prime_ideal_eq_of_mem h.mem hu hM

def DominatedBy (N : Locus.MaximalSystem L u z) (i : Fin n ↪ Fin m) : Prop :=
  ∀ᶠ a in (L : Filter ℕ), (B.N.prime a).asIdeal = M.chartIdeal j (B.Y a : Set X) ∧
    PrimeSpectrum.comap (rename i).toRingHom (N.prime a) = B.N.prime a ∧
    Locus.HasSection i (z a) (N.prime a) (B.N.prime a) ∧
    (zariskiTangent (N.prime a) (z a)).map (Locus.selectMap i).toLinearMap =
      zariskiTangent (B.N.prime a) (z a ∘ i)

theorem dominatedBy (h : M.BaseSamples L u g j Z x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hM : M.StableOverAlgebraics) (hm : ∀ k, Moderate L u g (fun a => M.chart j (x a) k))
    (N : Locus.MaximalSystem L u z) (i : Fin n ↪ Fin m) (hz : Gap L u g z)
    (hc : ∀ k, Negligible L u g (fun a => M.chart j (x a) k - z a (i k))) :
    B.DominatedBy N i := by
  filter_upwards [B.prime_ideal_eq h hu.2 hM,N.projection i B.N hu hm h.gap hz hc,
    N.section_of_residue i B.N hu hm h.gap hz hc,N.tangent_projection i B.N hu hm h.gap hz hc]
    with a hp ho hs ht
  exact ⟨hp,ho.1,hs,ht⟩

end ProjectiveModel.BaseLocus

namespace Variation

variable {V : Variation M r}

theorem AffineInput.graph_dominates (e : V.AffineInput L u g Z)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    e.B.DominatedBy e.N e.idx := by
  have ht (i) : (fun a => e.x a (e.idx i)) =ᶠ[(L : Filter ℕ)] fun a => M.chart e.j (e.y a) i :=
    e.coords.mono fun _ h => (congrFun h i).symm
  exact e.B.dominatedBy e.base hu hM (fun i => (e.sample.point (e.idx i)).congr (ht i)) e.N e.idx e.gap
    (fun i => (e.close (e.idx i)).congr ((ht i).sub .rfl))

theorem FrameChart.NearGraph.graph_dominates {p : Vec m} {F : V.FrameChart p} (e : F.NearGraph)
    (hM : M.StableOverAlgebraics) (N : e.System) (B : e.Base) : B.DominatedBy N e.idx := by
  let hu := e.representative.scale
  have ht (i) : (fun a => e.z a (e.idx i)) =ᶠ[(e.L : Filter ℕ)] fun a => M.chart F.j (e.y a) i :=
    e.coords.mono fun _ h => (congrFun h i).symm
  have hm (i) : Moderate e.L e.u e.g (fun a => e.z a i) := by
    simpa only [sub_sub_cancel] using (moderate_const hu (p i)).sub hu (e.representative.close i).moderate
  apply B.dominatedBy e.samples hu hM (fun i => (hm (e.idx i)).congr (ht i)) N e.idx e.representative.gap
  intro i
  apply (negligible_zero _ _ _).congr
  exact (ht i).mono fun _ h => (sub_eq_zero.mpr h.symm).symm

end Variation
end
end ZilberPink.Coordinates
