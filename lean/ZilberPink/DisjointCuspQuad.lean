import ZilberPink.DisjointCuspTransfer

/-!
# Disjoint matches on the image of a divisor
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors AffineLine PeriodSquare
noncomputable section

def OnProduct (Z : Subvariety quad.X) : Prop :=
  ∃ G H : Graph, G.Rational ∧ H.Rational ∧ Z ≤ product G H

theorem bound_quad {C : Subvariety quad.X} (hd : 3 ≤ sdim C)
    (h₁ : ∃ x ∈ (C : Set quad.X), ¬ PeriodMatch (coord x.fst.fst) (coord x.fst.snd))
    (h₂ : ∃ x ∈ (C : Set quad.X), ¬ PeriodMatch (coord x.snd.fst) (coord x.snd.snd)) :
    Bound C OnProduct := by
  have h (Z : Subvariety quad.X) (hz : sdim C ≤ sdim Z + 1) (G H : Graph) (hg : G.Rational)
      (hh : H.Rational) (he : Z ≤ product G H) : sdim C ≤ 3 ∧ Z = product G H := by
    have hdim := dim_product hg hh
    have hl := (sdim_strictMono quad.smooth.1).monotone he
    refine ⟨by omega,?_⟩
    by_contra hn
    have ht := sdim_strictMono quad.smooth.1 (lt_of_le_of_ne he hn)
    omega
  by_cases hd' : sdim C ≤ 3
  · obtain ⟨D,hD,hn,he⟩ := bounds_products hd' h₁ h₂
    refine ⟨D,hD,hn,?_⟩
    rintro Z ht hz ⟨G,H,hg,hh,hle⟩
    rw [(h Z hz G H hg hh hle).2] at ht ⊢
    exact he G H hg hh ht
  refine ⟨∅,isClosed_empty,C.isIrreducible.nonempty.empty_ssubset.not_ge,?_⟩
  rintro Z _ hz ⟨G,H,hg,hh,hle⟩
  exact (hd' (h Z hz G H hg hh hle).1).elim

variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (hi : Function.Injective (values f))
    {Y : Subvariety S.X} {x : S.X} (hx : x ∈ (Y : Set S.X)) (hp : Pattern f Y (values f x))
    (hd : ((parameterClasses (values f x)).ncard:ℤ) ≤ sdim Y + 1)

include hf hi hx hp hd in
theorem select_quad (e : Fin 4 → I) (he : Free (values f x ∘ e)) :
    Bound Y (fun Z => ∃ v, Pattern f Z v ∧ TwoPairs (v ∘ e)) := by
  let g : S.X → quad.X := fun y => ⟨edge f (e 0) (e 1) y,edge f (e 2) (e 3) y⟩
  have h : S.M.RegularInCharts quad.M g :=
    (TriangleCusp.edgeRegular hf (e 0) (e 1)).segreMk (TriangleCusp.edgeRegular hf (e 2) (e 3))
  have hh (t : S.X) (j : Fin 4) : f (e j) t = axes j (g t) := by fin_cases j <;> rfl
  have hl := projection_dim h hf hi hp hd e he hh
  have ht : g x ∈ (h.imageClosure Y : Set quad.X) := subset_closure ⟨x,hx,rfl⟩
  refine Bound.lift h (bound_quad (C:=h.imageClosure Y) (by omega)
    ⟨g x,ht,he.2 0 1 (by decide)⟩ ⟨g x,ht,he.2 2 3 (by decide)⟩) ?_
  rintro Z _ ⟨v,hZ,ha,hb⟩
  obtain ⟨G,hg,h₁⟩ := hZ.curve _ _ ha
  obtain ⟨H,hh,h₂⟩ := hZ.curve _ _ hb
  exact ⟨G,H,hg,hh,closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact ⟨h₁ y hy,h₂ y hy⟩)
    (product G H).isClosed⟩

end
end ZilberPink.Legendre.DisjointCusp
