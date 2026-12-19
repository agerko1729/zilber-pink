import ZilberPink.MixedCuspCut

/-! # Strictness for weight, Hodge and intersections of steps -/

namespace ZilberPink.MixedFiltrations.Morphism

open Set

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    {D : MixedFiltrations K E} {B : MixedFiltrations K V} {f : E →ₗ[K] V} {d e : ℤ} (h : Morphism D B f d e)

include h

theorem map_part {U S : Set (ℤ × ℤ)} (he : ∀ j p, (j,p) ∈ U ↔ (j+d,p+e) ∈ S) :
    (D.part U).map f = f.range ⊓ B.part S := by
  have hh (x) : f (D.cut U x) = B.cut S (f x) := DFunLike.congr_fun (h.cut he) x
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    rw [← D.cut_id hx,hh]
    exact B.cut_mem _ _
  rintro y ⟨⟨x,rfl⟩,hy⟩
  exact ⟨D.cut U x,D.cut_mem _ _,(hh x).trans (B.cut_id hy)⟩

theorem map_weight (j : ℤ) : (D.W j).map f = f.range ⊓ B.W (j+d) := by
  rw [D.W_eq,B.W_eq]
  exact h.map_part fun i _ => by change i ≤ j ↔ i+d ≤ j+d;omega

theorem map_hodge (p : ℤ) : (D.F p).map f = f.range ⊓ B.F (p+e) := by
  rw [D.F_eq,B.F_eq]
  exact h.map_part fun _ q => by change p ≤ q ↔ p+e ≤ q+e;omega

theorem map_front (j p : ℤ) : (D.front j p).map f = f.range ⊓ B.front (j+d) (p+e) := by
  rw [D.front_eq,B.front_eq]
  exact h.map_part fun i q => by change (i ≤ j ∧ p ≤ q) ↔ (i+d ≤ j+d ∧ p+e ≤ q+e);omega

end ZilberPink.MixedFiltrations.Morphism
