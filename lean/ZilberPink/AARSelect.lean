import ZilberPink.AAETangent
import ZilberPink.ZOLifts

/-!
# The affine tests after adjoining coordinates

Projection must be onto on the tangent spaces. The discrepancy
and base parameters are composed with the same projection.
-/

namespace ZilberPink

open Filter Coordinates Precision Separation MvPolynomial
open scoped Topology
noncomputable section

namespace Precision.Locus

variable {m b : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m} {w : ℕ → Vec b}

theorem MaximalSystem.tangent_rows (G : MaximalSystem I u w) (j : Fin m ↪ Fin b) (N : MaximalSystem I u z)
    (h : ∀ a, w a ∘ j = z a) (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ a in (I : Filter ℕ), ∀ v, (atPoint (N.p a) (z a)).mulVec v ∈ free N.s ↔
      ∃ t, (atPoint (G.p a) (w a)).mulVec t ∈ free G.s ∧ selectMap j t = v := by
  have he : z = fun a => w a ∘ j := (funext h).symm
  subst z
  filter_upwards [G.exact_tangent_projection j N hu,N.system.zero,G.system.zero] with a he hn hg v
  rw [show N.prime a = (N.chart a).prime from rfl,show G.prime a = (G.chart a).prime from rfl,
    (N.chart a).zariskiTangent_eq hn,(G.chart a).zariskiTangent_eq hg] at he
  rw [← (N.chart a).tangent v]
  change v ∈ (fderiv ℂ (N.chart a).c 0).toLinearMap.range ↔ _
  rw [← he]
  constructor
  · rintro ⟨w,hw,hv⟩
    exact ⟨w,((G.chart a).tangent w).mp hw,hv⟩
  rintro ⟨w,hw,hv⟩
  exact ⟨w,((G.chart a).tangent w).mpr hw,hv⟩

end Precision.Locus

namespace Coordinates.Variation.FrameChart

variable {X : Type} [TopologicalSpace X] {n r m b : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : Vec m} (F : V.FrameChart x)
    (j : Fin m ↪ Fin b) {w : Vec b} (h : w ∘ j = x)

def extendBy : V.FrameChart w where
  s := F.s
  base := F.base
  j := F.j
  chart := F.chart
  analytic := F.analytic
  immersed := F.immersed
  i := F.i
  mem := F.mem
  S := F.S
  frame := F.frame
  π := F.π ∘ Locus.selectMap j
  π₀ := (congrArg F.π h).trans F.π₀
  projection := F.projection.comp_of_eq ((Locus.selectMap j).analyticAt _) h
  θ := F.θ ∘ Locus.selectMap j
  θ₀ := (congrArg F.θ h).trans F.θ₀
  marking i k := (F.marking i k).comp_of_eq ((Locus.selectMap j).analyticAt _) h

theorem extendBy_derivative (t : Vec b) :
    derivativeAt (F.extendBy j h).θ w t = derivativeAt F.θ x (Locus.selectMap j t) := by
  have he : Locus.selectMap j w = x := h
  change derivativeAt (F.θ ∘ Locus.selectMap j) w t = _
  rw [derivativeAt_comp (fun i k => he.symm ▸ (F.marking i k).differentiableAt)
    (Locus.selectMap j).differentiableAt,he,ContinuousLinearMap.fderiv]

theorem extendBy_recovers {i : Fin n ↪ Fin m} {l : Fin n} (hr : F.RecoversBase i l) :
    (F.extendBy j h).RecoversBase (i.trans j) l := by
  refine ⟨hr.1,hr.2.1.trans (congrArg (fun t => t ∘ i) h).symm,?_⟩
  have ht : Tendsto (Locus.selectMap j) (𝓝 w) (𝓝 x) := h ▸ (Locus.selectMap j).continuous.tendsto w
  exact ht.eventually hr.2.2

variable {s : Finset (Fin m)} {s' : Finset (Fin b)} {p : PolyField m} {p' : PolyField b}
  (he : ∀ v, (Locus.atPoint p x).mulVec v ∈ Locus.free s ↔
    ∃ t, (Locus.atPoint p' w).mulVec t ∈ Locus.free s' ∧ Locus.selectMap j t = v)

include he in
theorem extendBy_lifts [IrreducibleSpace X] {Y : Subvariety X} (hl : F.AffineLifts s p Y) :
    (F.extendBy j h).AffineLifts s' p' Y := by
  obtain ⟨y,hy,hi,hG,hr,hl⟩ := hl
  refine ⟨y,hy,hi,hG,hr,fun T hT => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hl T hT
  obtain ⟨t,ht,rfl⟩ := (he v).mp hv
  exact ⟨t,ht,by rw [extendBy_derivative]; exact hv'⟩

include he in
theorem extendBy_rows {a k : ℕ} {A : Matrix (Fin a) (Fin m) ℂ} {P : Matrix (Fin k) (Fin m) ℂ}
    (R : Matrix (Fin m) (Fin b) ℂ) (hR : ∀ v, R.mulVec v = Locus.selectMap j v)
    (hr : F.AffineRows s p A P) :
    (F.extendBy j h).AffineRows s' p' (A*R) (P*R) := by
  obtain ⟨π,hπ⟩ := hr
  refine ⟨π,fun t ht hk => ?_⟩
  rw [← Matrix.mulVec_mulVec,hR] at hk
  obtain ⟨hu,hv⟩ := hπ _ ((he _).mpr ⟨t,ht,rfl⟩) hk
  refine ⟨?_,by rw [extendBy_derivative]; exact hv⟩
  have hx : Locus.selectMap j w = x := h
  change π (fderiv ℂ (F.π ∘ Locus.selectMap j) w t) = _
  rw [fderiv_comp _ (hx.symm ▸ F.projection.differentiableAt) (Locus.selectMap j).differentiableAt,
    hx,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,← Matrix.mulVec_mulVec,hR,hu]

end Coordinates.Variation.FrameChart
end
end ZilberPink
