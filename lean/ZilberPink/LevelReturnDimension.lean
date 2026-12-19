import ZilberPink.LevelReturnKernel
import ZilberPink.LevelReturnProjection
import ZilberPink.AASIsolated

/-!
# When a moving tuple above an arithmetic curve still has dimension at most one
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open MvPolynomial Set
variable (N : MaximalSystem L u x) (ι : Fin q → Fin n)

def IsolatedUnder : Prop :=
  ∀ᶠ a in (L : Filter ℕ), ∀ᶠ v in 𝓝 (x a), v ∈ PrimeChart.locus (N.prime a) → v ∘ ι = x a ∘ ι → v = x a

theorem isolatedUnder_id : N.IsolatedUnder id := .of_forall fun _ => .of_forall fun _ _ h => h

theorem isolatedUnder_of_low (hu : Tendsto u (L : Filter ℕ) atTop)
    {P : ℕ → Finset (JetRing n)} (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ P a, eval (x a) p = 0)
    (hi : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ v in 𝓝 (x a), (∀ p ∈ P a, eval v p = 0) → v ∘ ι = x a ∘ ι → v = x a) :
    N.IsolatedUnder ι := by
  have he : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ P a, p ∈ (N.prime a).asIdeal := by
    apply hP.eventually_all
    intro f hf h
    apply (N.low_iff hu hf).mpr
    filter_upwards [hx] with a hx
    exact (h a).elim (hx _) (fun e => by rw [e,map_zero])
  filter_upwards [hi,he] with a hi he
  exact hi.mono fun v hv h => hv (fun p hp => h p (he p hp))

end
end ZilberPink.Precision.Locus.MaximalSystem

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {m : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec m}
    (N : MaximalSystem I u y) (ι : Fin (n+1) → Fin m)
open MvPolynomial

private theorem graph_isolated (v : Vec (n+1)) (hv : v ∈ G.planeModel.F.affine) :
    ∀ᶠ w in 𝓝 v, w ∈ G.planeModel.F.affine → w 0 = v 0 → w = v := by
  obtain ⟨s,hs⟩ := G.planeModel.F.realized ⟨v,hv⟩
  let A := {w ∈ G.planeModel.F.affine | w 0 = v 0}
  have ha : A.Finite := by
    apply (((G.planeModel.S.size (G.planeModel.π s)).1).image G.planeModel.F.pos).subset
    intro w hw
    obtain ⟨t,ht⟩ := G.planeModel.F.realized ⟨w,hw.1⟩
    exact ⟨t,Subtype.ext ((congrFun ht 0).trans (hw.2.trans (congrFun hs 0).symm)),ht⟩
  have hc : IsClosed (A \ {v}) := (ha.subset diff_subset).isClosed
  filter_upwards [hc.isOpen_compl.eventually_mem (show v ∉ A \ {v} from fun h => h.2 rfl)] with w hw h he
  exact not_not.mp (fun hn => hw ⟨⟨h,he⟩,hn⟩)

include hG hx in
theorem dimension_of_isolated_curve (hu : Tendsto u (I : Filter ℕ) atTop)
    (hy : ∀ᶠ a in (I : Filter ℕ), y a ∘ ι ∈ G.planeModel.F.affine) (hi : N.IsolatedUnder ι) : dimension N.s ≤ 1 := by
  obtain ⟨_,_,h⟩ := hG.exists_level_kernel hx
  obtain ⟨K,_⟩ := h Unit 1 continuous_const
  obtain ⟨f,_,_,hf⟩ := K.arithmetic_base.projection N hu ι hy
  obtain ⟨a,hy,hi,hf,h₀⟩ := (hy.and (hi.and (hf.and N.system.zero))).exists
  let A := N.chart a
  have hv : y a ∈ A.regularOpen f := by
    have hh : A.c 0 ∈ PrimeChart.locus A.prime := (A.eventually_locus h₀).self_of_nhds
    rw [A.center] at hh
    refine ⟨hh,?_⟩
    rw [map_mul,RingHom.map_det]
    exact mul_ne_zero (N.det a) hf.1
  obtain ⟨ψ,q,hψ,_,hψ₀,hl,_⟩ := A.regularAt_open f h₀ hv
  let F : Vec (dimension N.s) → Vec 1 := fun t _ => ψ t (ι 0)
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp hψ _
  apply dim_le_of_isolated_fiber hF
  have ht : Tendsto ψ (𝓝 0) (𝓝 (y a)) := hψ₀ ▸ hψ.continuousAt.tendsto
  have hp : Continuous (fun v : Vec m => v ∘ ι) := continuous_pi fun i => continuous_apply (ι i)
  have hg := (hp.tendsto _).eventually (graph_isolated _ hy)
  filter_upwards [hl,ht.eventually hi,ht.eventually hg] with t h hi hg he
  have he : ψ t (ι 0) = y a (ι 0) := (congrFun he 0).trans (congrFun hψ₀ (ι 0))
  have hx := hi h.1.1 (hg (hf.2 h.1) he)
  exact (h.2.symm.trans (congrArg q (hx.trans hψ₀.symm))).trans hl.self_of_nhds.2

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
