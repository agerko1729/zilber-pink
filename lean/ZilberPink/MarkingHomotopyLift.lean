import ZilberPink.ZVMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Equivariant lifts under a homotopy of plane maps

Uniqueness along each path in the homotopy keeps
the lift equivariant for the given deck labels.
-/

namespace ZilberPink.Energy.Cut

open Set unitInterval Hermitian Function

variable {F Ω Θ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ]
  {X : FlatCover F Ω} {Y : FlatCover F Θ}

theorem markedMap_of_homotopy {H : I × ℂ → ℂ} (hc : Continuous H)
    (hm : ∀ t : I, MapsTo (fun z => H (t,z)) X.base Y.base)
    {g : Ω → Θ} (hg : Continuous g) (he : ∀ a p, g (X.deck a p) = Y.deck a (g p))
    (h₀ : ∀ p, H (0,X.z p) = Y.z (g p)) {f : ℂ → ℂ}
    (h₁ : ∀ z ∈ X.base, H (1,z) = f z) (hb : BijOn f X.base Y.base)
    (hf : ∀ z ∈ X.base, ContDiffAt ℝ 1 f z) :
    ∃ φ : MarkedMap X Y, φ.base = f := by
  let k : C(Ω, Θ) := ⟨g,hg⟩
  let h : C(I × Ω, Y.base) := ⟨fun u => ⟨H (u.1,X.z u.2),hm u.1 (X.proj u.2).property⟩,
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp (X.cover.continuous.comp continuous_snd)))).subtype_mk _⟩
  have hinit (p) : h (0,p) = Y.proj (k p) := Subtype.ext (h₀ p)
  let L := Y.cover.liftHomotopy h k hinit
  have hi (p : Ω) : L (0,p) = g p := Y.cover.liftHomotopy_zero h k hinit p
  have hl (t : I) (p : Ω) : Y.z (L (t,p)) = H (t,X.z p) :=
    congrArg Subtype.val (congrFun (Y.cover.liftHomotopy_lifts h k hinit) (t,p))
  have hd (a : F) (p : Ω) : L (1,X.deck a p) = Y.deck a (L (1,p)) := by
    let u := fun t : I => L (t,X.deck a p)
    let v := fun t : I => Y.deck a (L (t,p))
    have hu : Continuous u := L.continuous.comp (continuous_id.prodMk continuous_const)
    have hv : Continuous v := (Y.continuous a).comp (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hp : Y.proj ∘ u = Y.proj ∘ v := by
      funext t
      change Y.proj (L (t,X.deck a p)) = Y.proj (Y.deck a (L (t,p)))
      rw [Y.preserves]
      apply Subtype.ext
      change Y.z (L (t,X.deck a p)) = Y.z (L (t,p))
      rw [hl,hl,show X.z (X.deck a p) = X.z p from congrArg Subtype.val (X.preserves a p)]
    have hh : u 0 = v 0 := by
      change L (0,X.deck a p) = Y.deck a (L (0,p))
      rw [hi,hi,he]
    exact congrFun (Y.cover.eq_of_comp_eq hu hv hp 0 hh) 1
  let φ : MarkedMap X Y :=
    { base := f
      bij := hb
      smooth := hf
      lift := fun p => L (1,p)
      continuous := L.continuous.comp (continuous_const.prodMk continuous_id)
      proj := fun p => (hl 1 p).trans (h₁ _ (X.proj p).property)
      equivariant := hd }
  exact ⟨φ,rfl⟩

end ZilberPink.Energy.Cut
