import ZilberPink.YPBasis
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-! Analytic continuation by local solutions, read in the original fibers. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Set Filter unitInterval
open scoped Topology
noncomputable section

variable {D : Set ℂ} {α : Type} {R : (ℂ → α) → ℂ → Prop} {x y : D}

/-- A branch along a continuous path has a local solution germ at every parameter. -/
def Along (R : (ℂ → α) → ℂ → Prop) (γ : Path x y) (f : I → α) : Prop :=
  ∀ s, ∃ F, (∀ᶠ z in 𝓝 (γ s).val, R F z) ∧ ∀ᶠ t in 𝓝 s, f t = F (γ t).val

/-- Normalized local solution maps and uniqueness of germs for initial data. -/
structure Table (D : Set ℂ) (R : (ℂ → α) → ℂ → Prop) where
  patch : D → Set ℂ
  open_patch : ∀ x, IsOpen (patch x)
  mem : ∀ x, x.val ∈ patch x
  read : D → ℂ → α ≃ α
  initial : ∀ x a, read x x.val a = a
  solves : ∀ x a z, z ∈ patch x → ∀ᶠ t in 𝓝 z, R (fun w => read x w a) t
  unique : ∀ {x : D} {F G : ℂ → α}, (∀ᶠ z in 𝓝 x.val, R F z) →
    (∀ᶠ z in 𝓝 x.val, R G z) → F x.val = G x.val → F =ᶠ[𝓝 x.val] G

namespace Table

variable (C : Table D R)

theorem follows {γ : Path x y} {f : I → α} (h : Along R γ f) (s : I) (i : D)
    (hi : (γ s).val ∈ C.patch i) : ∀ᶠ t in 𝓝 s,
      f t = C.read i (γ t).val ((C.read i (γ s).val).symm (f s)) := by
  obtain ⟨F,hF,he⟩ := h s
  have hk := C.unique (x := γ s) hF (C.solves i ((C.read i (γ s).val).symm (f s)) _ hi)
    (he.self_of_nhds.symm.trans ((C.read i (γ s).val).apply_symm_apply _).symm)
  filter_upwards [he,(continuous_subtype_val.comp γ.continuous).continuousAt.eventually hk] with t ht hh
  exact ht.trans hh

include C in
theorem eq_of_same {γ : Path x y} {f g : I → α} (hf : Along R γ f) (hg : Along R γ g)
    {s : I} (he : f s = g s) : f = g := by
  let E := fun t => f t = g t
  have hl : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun u => by
    filter_upwards [C.follows hf u _ (C.mem _), C.follows hg u _ (C.mem _)] with t ht hk
    apply propext
    change f t = g t ↔ f u = g u
    rw [ht,hk, (C.read _ _).injective.eq_iff, (C.read _ _).symm.injective.eq_iff]
  funext t
  change E t
  rw [hl.apply_eq_of_preconnectedSpace t s]
  exact he

variable [TopologicalSpace α] [DiscreteTopology α]

def bundle : FiberBundleCore D D α where
  baseSet i := Subtype.val ⁻¹' C.patch i
  isOpen_baseSet i := (C.open_patch i).preimage continuous_subtype_val
  indexAt := id
  mem_baseSet_at := C.mem
  coordChange i j z a := (C.read j z.val).symm (C.read i z.val a)
  coordChange_self _ _ _ _ := Equiv.symm_apply_apply _ _
  coordChange_comp _ _ _ _ _ _ := by rw [Equiv.apply_symm_apply]
  continuousOn_coordChange i j p hp := by
    let b := (C.read j p.1.val).symm (C.read i p.1.val p.2)
    have h := C.unique (x := p.1) (C.solves i p.2 _ hp.1.1) (C.solves j b _ hp.1.2)
      ((C.read j p.1.val).apply_symm_apply _).symm
    have hk : ∀ᶠ a in 𝓝 p.2, a = p.2 := by simp [nhds_discrete]
    apply ContinuousAt.continuousWithinAt
    apply Filter.EventuallyEq.continuousAt (y := b)
    filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually h,
      continuousAt_snd.eventually hk] with q hq hq'
    change C.read i q.1.val p.2 = C.read j q.1.val b at hq
    rw [hq',hq,Equiv.symm_apply_apply]

theorem covering : IsCoveringMap C.bundle.proj := FiberBundle.isCoveringMap

def fiber (x : D) : α ≃ (C.bundle.proj ⁻¹' {x}) where
  toFun a := ⟨⟨x,a⟩,rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,a⟩,hy⟩
    change y = x at hy
    subst y
    rfl

end Table
end
end ZilberPink.Fuchsian.Infinitesimal
