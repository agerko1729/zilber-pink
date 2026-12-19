import ZilberPink.YRDiagram

/-!
# Comparing two identifications of a paired diagram

The target needs only the three arrows of the paired diagram.
The additional quotient by the meridian spaces is used on the
source side alone.
-/

namespace ZilberPink.PairedFlags.Diagram

variable {K E Z Y T L L₀ : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T]
    [AddCommGroup L] [Module K L] [AddCommGroup L₀] [Module K L₀]
    (G : Diagram K E Z Y T L L₀)

structure Iso (t : E →ₗ[K] Y) (s : T →ₗ[K] Y) (p : T →ₗ[K] L × L₀)
    (D : L ≃ₗ[K] L) (D₀ : L₀ ≃ₗ[K] L₀) where
  top : E ≃ₗ[K] E
  middle : Y ≃ₗ[K] Y
  sub : T ≃ₗ[K] T
  quotient : ∀ x, t (top x) = middle (G.q (G.π x))
  inclusion : ∀ y, s (sub y) = middle (G.j y)
  pair : ∀ y, p (sub y) = (D (G.pair y).1, D₀ (G.pair y).2)

variable {G} {t : E →ₗ[K] Y} {s : T →ₗ[K] Y} {p : T →ₗ[K] L × L₀}
    {D₁ D₂ : L ≃ₗ[K] L} {B₁ B₂ : L₀ ≃ₗ[K] L₀}

def Iso.ratio (A : G.Iso t s p D₁ B₁) (C : G.Iso t s p D₂ B₂) :
    G.Operator (D₁.trans D₂.symm).toLinearMap (B₁.trans B₂.symm).toLinearMap where
  top := (A.top.trans C.top.symm).toLinearMap
  middle := (A.middle.trans C.middle.symm).toLinearMap
  sub := (A.sub.trans C.sub.symm).toLinearMap
  quotient x := by
    apply C.middle.injective
    change C.middle (G.q (G.π (C.top.symm (A.top x)))) = C.middle (C.middle.symm (A.middle (G.q (G.π x))))
    rw [← C.quotient, C.top.apply_symm_apply, A.quotient, C.middle.apply_symm_apply]
  inclusion y := by
    apply C.middle.injective
    change C.middle (G.j (C.sub.symm (A.sub y))) = C.middle (C.middle.symm (A.middle (G.j y)))
    rw [← C.inclusion, C.sub.apply_symm_apply, A.inclusion, C.middle.apply_symm_apply]
  pair y := by
    change G.pair (C.sub.symm (A.sub y)) = (D₂.symm (D₁ (G.pair y).1), B₂.symm (B₁ (G.pair y).2))
    have h := C.pair (C.sub.symm (A.sub y))
    rw [C.sub.apply_symm_apply, A.pair] at h
    exact Prod.ext (D₂.eq_symm_apply.mpr (congrArg Prod.fst h.symm))
      (B₂.eq_symm_apply.mpr (congrArg Prod.snd h.symm))

end ZilberPink.PairedFlags.Diagram
