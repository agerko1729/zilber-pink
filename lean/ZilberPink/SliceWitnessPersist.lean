import ZilberPink.SliceWitnessRegion
import ZilberPink.LevelReturnLabels

/-!
# Extending the prescribed equations along an entire new slice
-/

/-!
## Accumulating polynomial zeros on a punctured-plane cover
-/

namespace ZilberPink.RiemannCover.Model

open Set Function Filter Metric PathCover Coordinates PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

theorem polynomial_zero_of_accumulation (p : Pol (n+1)) {x : Vec (n+1)} (hx : x ∈ M.F.affine)
    (hz : eval x p = 0) (h : ∃ᶠ y in 𝓝 x, y ∈ M.F.affine ∧ y ≠ x ∧ eval y p = 0) :
    ∀ t ∈ M.F.affine, eval t p = 0 := by
  let S := {t ∈ M.F.affine | eval t p = 0}
  let w : S := ⟨x,hx,hz⟩
  let f : S → M.Ω := fun t => M.F.affineEquiv.symm ⟨t.val,t.property.1⟩
  have hc : Continuous f := M.F.affineEquiv.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he (s : S) : M.F.pos (f s) = s.val := congrArg Subtype.val (M.F.affineEquiv.apply_symm_apply _)
  have hn : ∃ᶠ t in 𝓝 w, f t ≠ f w := by
    by_contra! ho
    rw [nhds_subtype] at ho
    obtain ⟨U,hU,hs⟩ := mem_comap.mp ho
    obtain ⟨t,⟨ht,hn,hz⟩,hu⟩ := (h.and_eventually hU).exists
    let s : S := ⟨t,ht,hz⟩
    exact hn ((he s).symm.trans ((congrArg M.F.pos (hs (show s.val ∈ U from hu))).trans (he w)))
  have hg := Sheets.Controlled.polynomial M.F.controlled_pos p
  have hh : ∀ t, eval (M.F.pos t) p = 0 := LevelReturn.controlled_zero M hg hc.continuousAt hn
    (.of_forall fun t => (he t).symm ▸ t.property.2)
  intro t ht
  obtain ⟨y,hy⟩ := M.F.realized ⟨t,ht⟩
  exact (congrArg (fun t : Vec (n+1) => MvPolynomial.eval t p) (show t = M.F.pos y from hy.symm)).trans (hh y)

end
end ZilberPink.RiemannCover.Model

/-! ## Persistence along the slice -/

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

variable [IrreducibleSpace X]

theorem plate_of_accumulation {a : A.offsets} {B : Set (Vec ((n+1)+d))} {T : Finset (JetRing (n+1))}
    {w : Vec ((n+1)+d)} (hw : w ∈ B) (ha : w ∘ R n d = a.val)
    (hp : eval (w ∘ L n d) F.pole ≠ 0)
    (hg : ∀ v ∈ B, eval (v ∘ L n d) F.pole ≠ 0 →
      (v ∘ L n d) ∈ range (F.position A) ∧ F.offsetMap A (v ∘ L n d) = v ∘ R n d)
    (hz : ∀ v ∈ B, v ∘ L n d ∈ zeros T)
    (hf : ∃ᶠ v in 𝓝 w, v ∈ B ∧ v ∘ R n d = w ∘ R n d ∧ v ≠ w) :
    w ∘ L n d ∈ F.plate A a ∧ F.plate A a ⊆ zeros T := by
  let G := (F.curve (A.line a)).planeModel
  have he : G.F.affine = F.plate A a := F.affine_eq_plate A a
  have hm (v) (hv : v ∈ B) (h : v ∘ R n d = w ∘ R n d) (hp : eval (v ∘ L n d) F.pole ≠ 0) :
      v ∘ L n d ∈ G.F.affine := by
    obtain ⟨hu,hh⟩ := hg v hv hp
    rw [he]
    exact ⟨hu,hh.trans (h.trans ha)⟩
  let j := selectMap (L n d)
  have hc : ∀ᶠ v in 𝓝 w, eval (v ∘ L n d) F.pole ≠ 0 :=
    ((continuous_eval F.pole).comp j.continuous).continuousAt.eventually_ne hp
  have hh : ∃ᶠ t in 𝓝 (w ∘ L n d), t ∈ G.F.affine ∧ t ≠ w ∘ L n d ∧ t ∈ zeros T := by
    apply (j.continuous.tendsto w).frequently
    refine (hf.and_eventually hc).mono fun v h => ⟨hm v h.1.1 h.1.2.1 h.2,?_,hz v h.1.1⟩
    exact fun ht => h.1.2.2 (HodgeSum.ext_vec ht h.1.2.1)
  have hv := hm w hw rfl hp
  rw [← he]
  exact ⟨hv,fun t ht p h => G.polynomial_zero_of_accumulation p hv (hz w hw p h)
    (hh.mono fun _ hv => ⟨hv.1,hv.2.1,hv.2.2 p h⟩) t ht⟩

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
