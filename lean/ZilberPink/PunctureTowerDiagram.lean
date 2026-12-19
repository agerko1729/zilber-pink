import ZilberPink.PunctureTowerFiber

/-!
# Injection along the base implies injection on the punctured family

First shrink the projected loop to the base point. The
remaining vertical class is detected in the larger family.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates unitInterval Path.Homotopic.Quotient

noncomputable section

def inclusion {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) : C(A,B) :=
  ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

variable {n : ℕ} {U D : Set (Vec n)} (h : D ⊆ U) {f : Polynomial (Poly n)}
  (hm : f.Monic) (hg : U ⊆ good f)

def overIncl (f : Polynomial (Poly n)) : C(tube (k := 0) D f,tube (k := 0) U f) :=
  inclusion (fun _ hx => ⟨h hx.1,hx.2⟩)

include hg in
private theorem reflects_section (x : D) (hi : ReflectsAt (inclusion h) x) :
    ReflectsAt (overIncl h f) (tubeSection (k := 0) D hm x) := by
  intro γ hγ
  let p := inclusion h x
  let β : Path x x := γ.map (tubeProj (k := 0) D f).continuous
  have hb : mk (β.map (inclusion h).continuous) = refl p :=
    congrArg (fun a : Path.Homotopic.Quotient (tubeSection (k := 0) U hm p) (tubeSection (k := 0) U hm p) =>
      a.map (tubeProj (k := 0) U f)) hγ
  obtain ⟨α,he⟩ := vertical_tube (k := 0) (U := D) hm x γ (fun t => hg (h (γ t).property.1)) (hi β hb)
  have hp : mk (α.map (tubeFiber (k := 0) U hm p).continuous) = refl (tubeSection (k := 0) U hm p) := by
    have he' := congrArg (fun a : Path.Homotopic.Quotient (tubeSection (k := 0) D hm x) (tubeSection (k := 0) D hm x) =>
      a.map (overIncl h f)) he
    exact he'.trans hγ
  have hα := reflects_vertical hm p hg α hp
  rw [← he]
  exact congrArg (fun a : Path.Homotopic.Quotient (fiberPoint hm x.val) (fiberPoint hm x.val) =>
    a.map (tubeFiber (k := 0) D hm x)) hα

include hm hg in
theorem reflects_tube (hi : ∀ x, ReflectsAt (inclusion h) x) (y : tube (k := 0) D f) :
    ReflectsAt (overIncl h f) y := by
  let x : D := tubeBase (k := 0) D f y
  have hs := reflects_section h hm hg x (hi x)
  letI := pathConnected_punctured (roots f x.val)
  have hz : y.val 0 ∈ punctured (roots f x.val) :=
    (mem_region hm).mp (by change Fin.cons (y.val 0) (Fin.tail y.val) ∈ region f; rw [Fin.cons_self_tail]; exact y.property.2)
  let z : punctured (roots f x.val) := ⟨y.val 0,hz⟩
  have hy : y = tubeFiber (k := 0) D hm x z := Subtype.ext (Fin.cons_self_tail _).symm
  let p := (PathConnectedSpace.somePath (fiberPoint hm x.val) z).map (tubeFiber (k := 0) D hm x).continuous
  exact hs.change (p.cast rfl hy)

end
end ZilberPink.PathCover.PolynomialOpen
