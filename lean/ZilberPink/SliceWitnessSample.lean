import ZilberPink.SliceWitnessSystem
import ZilberPink.SliceWitnessBranch
import ZilberPink.SliceWitnessOffsets
import ZilberPink.SliceWitnessLift
import ZilberPink.SliceWitnessPersist

/-!
# Replacing a complex parallel slice by one of subpower arithmetic cost
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

def Replacement (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
    (Q : Finset (JetRing ((n+1)+(n+1)))) (T : Finset (JetRing (n+1))) (z : Vec (n+1)) (s : ℕ) : Prop :=
  ∃ (a : A.offsets) (v : Vec (n+1)), ArithmeticCost a.val s s ∧
    JoinedIn (region F A Q T) z v ∧ v ∈ F.plate A a ∧ F.plate A a ⊆ zeros T

variable [IrreducibleSpace X] (a : ℕ → A.offsets) {z : ℕ → Vec (n+1)} {B : ℕ → Finset (JetRing (n+1))}

include D in
theorem exists_replacement (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hT : LowHeightList I u T)
    (hz : ∀ k, z k ∈ F.plate A (a k) ∩ Locus.positive (Q k))
    (ht : ∀ k, F.plate A (a k) ⊆ zeros (T k)) (hb : ∀ k, CutsOut F A (T k) (B k) (z k)) :
    ∃ b : ℕ → ℕ, Subpower I b u ∧ ∀ᶠ k in (I : Filter ℕ), Replacement F A (Q k) (B k) (z k) (b k) := by
  let U := fun k => Locus.positive (Q k) ∩ interior {y | y ∈ range (F.position A) → y ∈ zeros (T k) → y ∈ zeros (B k)}
  have hU k : IsOpen (U k) := (isOpen_positive _).inter isOpen_interior
  have hinit k : z k ∈ F.plate A (a k) ∩ U k := ⟨(hz k).1,(hz k).2,mem_interior_iff_mem_nhds.mpr (hb k)⟩
  have hsub k : F.plate A (a k) ∩ U k ⊆ region F A (Q k) (B k) :=
    fun _ h => ⟨⟨h.1.1,h.2.1⟩,interior_subset h.2.2 h.1.1 (ht k h.1)⟩
  obtain ⟨w,N,H,hw,ha,hd⟩ := exists_system a hu hU hinit
  obtain ⟨q,hq,hr,he⟩ := A.arithmetic_guard I a
  have hx k := (hw k).target_mem
  obtain ⟨v,hv,hpath⟩ := reachable D N H hu hq hQ (fun k => ⟨(hx k).1.1,(hx k).2.1⟩)
    (hr.mono fun k h => (ha k).symm ▸ h)
  obtain ⟨b,hb,hsmall⟩ := hv.select hu (R n d)
  have ho k : w k ∘ L n d ∈ range (F.position A) ∧ F.offsetMap A (w k ∘ L n d) = w k ∘ R n d :=
    ⟨(hx k).1.1,(hx k).1.2.trans (ha k).symm⟩
  have hg := prime_graph D N hu ho
  have hzero := prime_branch D N hu ho hT (fun k => ht k (hx k).1)
    (B:=B) (fun k => mem_interior_iff_mem_nhds.mp (hx k).2.2)
  have hf := N.fibers_of_projection_drop (R n d) H hu hd
  refine ⟨b,hb,?_⟩
  filter_upwards [hpath,hsmall,hg,hzero,hf] with k hpath hs hg hz hf
  have h := hpath.target_mem
  have halg : ∀ i, IsAlgebraic ℚ ((v k ∘ R n d) i) := by
    obtain ⟨J,hJ,_,hj,_⟩ := hs
    letI := hJ
    exact fun i => (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hj i⟩ : J)).algHom J.val
  let c : A.offsets := ⟨v k ∘ R n d,he _ halg h.2.2.2.1⟩
  have hm : MapsTo (selectMap (L n d)) (regularPiece N H F q k (Q k)) (region F A (Q k) (B k)) :=
    fun y hy => ⟨⟨(hg y hy.1.1 hy.2.2.1).1,hy.2.1⟩,hz y hy.1.1⟩
  have hjoin := ((hw k).mono (hsub k)).trans
    ((hpath.map_continuousOn (selectMap (L n d)).continuous.continuousOn).mono hm.image_subset)
  exact ⟨c,_,hs,hjoin,plate_of_accumulation (a:=c) h.1.1 rfl h.2.2.1 hg hz (hf _ h.1 h.2.2.2.2)⟩

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
