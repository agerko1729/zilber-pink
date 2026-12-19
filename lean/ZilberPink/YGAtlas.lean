import ZilberPink.YDLift
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Inverse charts of an open planar projection

Charts agree as germs on the overlaps of their images.
All derivatives are ordinary real derivatives in the
common planar coordinate.
-/

namespace ZilberPink.Energy

open Set Filter Function Metric
open scoped Topology

noncomputable section

structure PlaneChart {Ω : Type*} [TopologicalSpace Ω] (p : Ω → ℂ) where
  domain : Set ℂ
  lift : ℂ → Ω
  cont : Continuous lift
  proj : ∀ z ∈ domain, p (lift z) = z
  open_domain : IsOpen domain
  open_image : IsOpen (lift '' domain)

variable {Ω : Type*} [TopologicalSpace Ω] {p : Ω → ℂ} {x : Ω} {z : ℂ}

namespace PlaneChart

variable (T : PlaneChart p)

def region : Set Ω := T.lift '' T.domain

theorem mem (hz : z ∈ T.domain) : T.lift z ∈ T.region := ⟨z,hz,rfl⟩

theorem project (hx : x ∈ T.region) : p x ∈ T.domain := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [T.proj y hy]

theorem recover (hx : x ∈ T.region) : T.lift (p x) = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [T.proj y hy]

theorem injective : InjOn p T.region := fun _ hx _ hy he =>
  (T.recover hx).symm.trans ((congrArg T.lift he).trans (T.recover hy))

theorem image_eq {B : Set Ω} (h : B ⊆ T.region) :
    p '' B = T.domain ∩ T.lift ⁻¹' B := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨T.project (h hx),show T.lift (p x) ∈ B by rwa [T.recover (h hx)]⟩
  · rintro ⟨hz,hx⟩
    exact ⟨T.lift z,hx,T.proj z hz⟩

theorem agree (S : PlaneChart p) (hx : x ∈ T.region) (hy : x ∈ S.region) :
    T.lift =ᶠ[𝓝 (p x)] S.lift := by
  have he : T.lift (p x) ∈ S.region := by rwa [T.recover hx]
  filter_upwards [T.open_domain.mem_nhds (T.project hx),T.cont.continuousAt (S.open_image.mem_nhds he)] with z hz ht
  exact (S.recover ht).symm.trans (congrArg S.lift (T.proj z hz))

end PlaneChart

structure PlaneAtlas (Ω : Type*) [TopologicalSpace Ω] where
  proj : Ω → ℂ
  cont : Continuous proj
  chart : Ω → PlaneChart proj
  mem : ∀ x, x ∈ (chart x).region

namespace PlaneAtlas

variable (A : PlaneAtlas Ω) (q : Ω → ℝ)

def diff (x : Ω) : ℂ →L[ℝ] ℝ := fderiv ℝ (q ∘ (A.chart x).lift) (A.proj x)
def grad (x : Ω) : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm (A.diff q x)
def DiffAt (x : Ω) : Prop := DifferentiableAt ℝ (q ∘ (A.chart x).lift) (A.proj x)
def Regular : Prop := ∀ x, LocallyLipschitzOn (A.chart x).domain (q ∘ (A.chart x).lift)

variable {A q} (T : PlaneChart A.proj)

theorem diff_eq (hx : x ∈ T.region) : A.diff q x = fderiv ℝ (q ∘ T.lift) (A.proj x) :=
  (((A.chart x).agree T (A.mem x) hx).fun_comp q).fderiv_eq

theorem grad_eq (hx : x ∈ T.region) : A.grad q x = gradient (q ∘ T.lift) (A.proj x) := by
  rw [grad,diff_eq T hx,gradient]

theorem diffAt_iff (hx : x ∈ T.region) :
    A.DiffAt q x ↔ DifferentiableAt ℝ (q ∘ T.lift) (A.proj x) :=
  (((A.chart x).agree T (A.mem x) hx).fun_comp q).differentiableAt_iff

theorem outside (hx : x ∉ tsupport q) : A.DiffAt q x ∧ A.diff q x = 0 := by
  have hz : (A.chart x).lift (A.proj x) ∉ tsupport q := by rwa [(A.chart x).recover (A.mem x)]
  have hh : tsupport (q ∘ (A.chart x).lift) ⊆ (A.chart x).lift ⁻¹' tsupport q :=
    closure_minimal (fun _ hy => subset_closure hy) ((isClosed_tsupport q).preimage (A.chart x).cont)
  have h : A.proj x ∉ tsupport (q ∘ (A.chart x).lift) := fun ht => hz (hh ht)
  exact ⟨(HasFDerivAt.of_notMem_tsupport ℝ h).differentiableAt,fderiv_of_notMem_tsupport ℝ h⟩

end PlaneAtlas
end
end ZilberPink.Energy
