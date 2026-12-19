import ZilberPink.ParallelPlane
import ZilberPink.ParallelPrimes
import ZilberPink.LevelReturnDimension

/-!
# Low-prime dimension on a varying parallel curve
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

open MvPolynomial
variable (a : A.offsets)

def plate : Set (Vec (n+1)) := {v ∈ range (F.position A) | F.offsetMap A v = a.val}

theorem affine_eq_plate [IrreducibleSpace X] : (F.curve (A.line a)).planeModel.F.affine = F.plate A a :=
  Set.ext fun _ => F.affine_slice A a _

theorem finite_plate_fiber (t : ℂ) : {z ∈ F.plate A a | z 0 = t}.Finite := by
  let L := A.line a
  by_cases h : t ∈ punctured L.P
  · let w : punctured L.P := ⟨t,h⟩
    apply ((F.down_finite L w).image (F.curve L).planeModel.F.pos).subset
    rintro v ⟨hv,he⟩
    obtain ⟨y,rfl⟩ := (F.range_slice A a v).mpr hv
    exact ⟨y,Subtype.ext he,rfl⟩
  rw [show {z ∈ F.plate A a | z 0 = t} = ∅ from eq_empty_iff_forall_notMem.mpr (by
    rintro v ⟨hv,he⟩
    obtain ⟨y,rfl⟩ := (F.range_slice A a v).mpr hv
    exact h (he ▸ (F.down L y).property))]
  exact finite_empty

open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

variable {F A} (D : F.ParallelField A) {a : ℕ → A.offsets}

include D in
theorem prime_plate (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    (ht : Small I u (fun k => (a k).val)) (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ F.plate A (a k)) :
    ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k), MvPolynomial.eval v F.pole ≠ 0 → v ∈ F.plate A (a k) := by
  filter_upwards [D.prime_position N hu (hz.mono fun _ h => h.1),
    D.prime_offset N hu ht (hz.mono fun _ h => h.2)] with k h h' v hv hn
  exact ⟨h v hv hn,h' v hv⟩

include D in
theorem dimension_plate (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    (ht : Small I u (fun k => (a k).val)) (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ F.plate A (a k)) :
    dimension N.s ≤ 1 := by
  obtain ⟨k,h,hz,h₀⟩ := ((D.prime_plate N hu ht hz).and (hz.and N.system.zero)).exists
  let T := N.chart k
  have hv : z k ∈ T.regularOpen F.pole := by
    refine ⟨T.center_mem,?_⟩
    rw [map_mul,RingHom.map_det]
    exact mul_ne_zero (N.det k) ((D.equations _).mp hz.1).1
  obtain ⟨ψ,q,hψ,_,hψ₀,hl,_⟩ := T.regularAt_open F.pole h₀ hv
  let f : Vec (dimension N.s) → Vec 1 := fun t _ => ψ t 0
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp hψ _
  apply dim_le_of_isolated_fiber hf
  have ht' : Tendsto ψ (𝓝 0) (𝓝 (z k)) := hψ₀ ▸ hψ.continuousAt.tendsto
  let S := {v ∈ F.plate A (a k) | v 0 = z k 0} \ {z k}
  have hc : IsClosed S := ((F.finite_plate_fiber A (a k) _).subset diff_subset).isClosed
  filter_upwards [hl,ht'.eventually (hc.isOpen_compl.eventually_mem (show z k ∉ S from fun h => h.2 rfl))]
    with t h' ht he
  have he' : ψ t 0 = z k 0 := (congrFun he 0).trans (congrFun hψ₀ 0)
  have hp := h'.1.2
  rw [map_mul,mul_ne_zero_iff] at hp
  have hh : ψ t = z k := not_not.mp (fun hn => ht ⟨⟨h _ h'.1.1 hp.2,he'⟩,hn⟩)
  exact (h'.2.symm.trans (congrArg q (hh.trans hψ₀.symm))).trans hl.self_of_nhds.2

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
