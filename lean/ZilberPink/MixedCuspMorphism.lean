import ZilberPink.MixedCuspDefs

/-!
# Functoriality under maps of shifted filtrations

A shift by d in weight and e in first index is paired
with the shift d-e in the opposite filtration.
-/

namespace ZilberPink.MixedFiltrations

open Set

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    {D : MixedFiltrations K E} {B : MixedFiltrations K V} {f : E →ₗ[K] V} {d e : ℤ}

structure Morphism (D : MixedFiltrations K E) (B : MixedFiltrations K V) (f : E →ₗ[K] V) (d e : ℤ) : Prop where
  weight : ∀ j, MapsTo f (D.W j) (B.W (j+d))
  hodge : ∀ p, MapsTo f (D.F p) (B.F (p+e))
  opposite : ∀ q, MapsTo f (D.G q) (B.G (q+d-e))

namespace Morphism

variable (h : Morphism D B f d e)
include h

theorem back (j p : ℤ) : MapsTo f (D.back j p) (B.back (j+d) (p+e)) := by
  rintro x ⟨hx,hy⟩
  have hs := h.opposite (j-p+1) hy
  rw [show j-p+1+d-e = j+d-(p+e)+1 by omega] at hs
  exact ⟨h.weight j hx,hs⟩

theorem tail (j p : ℤ) : MapsTo f (D.tail j p) (B.tail (j+d) (p+e)) := by
  change D.tail j p ≤ (B.tail (j+d) (p+e)).comap f
  refine iSup₂_le fun i hi x hx => ?_
  exact B.back_le (add_le_add_left hi d) _ (h.back _ _ hx)

theorem piece (j p : ℤ) : MapsTo f (D.piece j p) (B.piece (j+d) (p+e)) := by
  intro x hx
  refine ⟨⟨h.weight _ hx.1.1,h.hodge _ hx.1.2⟩,?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx.2
  have ha := h.back j (p+1) hu
  have hb := h.tail (j-1) p hv
  rw [show p+1+e = p+e+1 by omega] at ha
  rw [show j-1+d = j+d-1 by omega] at hb
  exact Submodule.mem_sup.mpr ⟨_,ha,_,hb,(f.map_add u v).symm⟩

end Morphism
end ZilberPink.MixedFiltrations
