import ZilberPink.RelativeLineConfiguration
import ZilberPink.AAILine

/-!
# A pointed spread of a curve in a prescribed spread

The punctures and the projection to the initial parameter
space are constant on the distinguished fiber. Arithmetic
density makes these functions descend to the parameters
everywhere. The induced map on parameters is dominant.
-/

namespace ZilberPink.Coordinates.RelativeLine

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {z : A.X} (E : PointedSpread A z) {hb : B.M.StableOverAlgebraics}

def projection : Map E.stableS E.stableT := ⟨E.p,E.regular,E.equivariant⟩

def marking : Map E.stableT E.stableS := ⟨E.s,E.regular_section,E.equivariant_section⟩

theorem descends (g : Map E.stableS hb) (hg : ∀ y, g.f (E.i y) = g.f (E.i z)) (t : E.S.X) :
    g.f t = g.f (E.s (E.p t)) := by
  let h := g.comp ((marking E).comp (projection E))
  have he (y : A.X) : g.f (E.i y) = h.f (E.i y) := by
    change g.f (E.i y) = g.f (E.s (E.p (E.i y)))
    rw [E.p_i,← E.center,hg y]
  exact congrFun (E.eq_of_fiber g.regular h.regular hb g.equivariant h.equivariant he) t

theorem Map.dominant {ha : A.M.StableOverAlgebraics} (g : Map ha hb)
    (hz : B.M.arithmeticClosure {g.f z} = univ) : DenseRange g.f := by
  have h (σ : ArithmeticAut) : MapsTo (hb.act σ) (range g.f) (range g.f) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,g.equivariant σ y⟩
  have hd := hb.defined_of_mapsTo isClosed_closure (fun σ => (h σ).closure (hb.act σ).continuous)
  have hi := B.M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr (subset_closure (mem_range_self z)))
  rw [hz] at hi
  exact fun t => hi (mem_univ t)

variable (R : A.M.LineRestriction) (x : R.curve.C.X) (D : PointedSpread A (R.curve.f x))

def labels : Fin R.curve.P.card ≃ R.curve.P := by
  simpa only [Fintype.card_coe] using (Fintype.equivFin R.curve.P).symm

def coordinates : Fin (R.curve.P.card + 1) → R.curve.C.X → line.X :=
  Fin.cons (fun t => AffineLine.of (AffineLine.coord (R.curve.proj.f t)) (by simp))
    (fun j _ => AffineLine.of (labels R j).val (by simp))

theorem coordinates_regular (j : Fin (R.curve.P.card + 1)) :
    R.curve.C.M.RegularInCharts line.M (coordinates R j) := by
  let f : AffineLine.Space R.curve.P → line.X := fun t => AffineLine.of (AffineLine.coord t) (by simp)
  have hf : (AffineLine.model R.curve.P).SameCoordinates line.M f :=
    fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  exact Fin.cases (hf.regular.comp R.curve.proj.regular)
    (fun k => R.curve.C.M.regular_const line.M (AffineLine.of (labels R k).val (by simp))) j

theorem coordinates_injective (t : R.curve.C.X) : Injective (fun j => coordinates R j t) := by
  have hn (i : Fin R.curve.P.card) : coordinates R 0 t ≠ coordinates R i.succ t := by
    intro h
    have he : AffineLine.coord (R.curve.proj.f t) = (labels R i).val := congrArg (AffineLine.coord (F := ∅)) h
    exact AffineLine.coord_notMem (R.curve.proj.f t) (he.symm ▸ (labels R i).property)
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  · exact fun _ => rfl
  · exact fun h => (hn l h).elim
  · exact fun h => (hn k h.symm).elim
  intro h
  have he := congrArg (AffineLine.coord (F := ∅)) h
  have he' : (labels R k).val = (labels R l).val := he
  exact congrArg Fin.succ ((labels R).injective (Subtype.ext he'))

structure Diagram where
  E : PointedSpread R.curve.C x
  g : Map E.stableS D.stableS
  u : Fin (R.curve.P.card + 1) → Site E.stableS
  exact_loops : E.fiberLoops.range = E.baseLoops.ker
  original : ∀ t, g.f (E.i t) = D.i (R.curve.f t)
  sites : ∀ i t, (u i).f (E.i t) = coordinates R i t
  distinct : ∀ t, Injective (fun i => (u i).f t)

theorem exists_diagram : Nonempty (Diagram R x D) := by
  obtain ⟨E,g,u,he,ho,hs,hd⟩ := exists_spread D.stableS (D.regular_i.comp R.curve.regular)
    (coordinates R) (coordinates_regular R) (coordinates_injective R) x
  exact ⟨⟨E,g,u,he,ho,hs,hd⟩⟩

namespace Diagram

variable {R x D} (H : Diagram R x D)

def param : Map H.E.stableT D.stableT := (projection D).comp (H.g.comp (marking H.E))

theorem param_center : H.param.f H.E.b = D.b := by
  change D.p (H.g.f (H.E.s H.E.b)) = D.b
  rw [← H.E.center,H.original,D.p_i]

theorem dense_param : DenseRange H.param.f :=
  H.param.dominant (z := H.E.b) (by rw [H.param_center,D.generic])

theorem base_eq (t : H.E.S.X) : D.p (H.g.f t) = H.param.f (H.E.p t) := by
  apply descends H.E ((projection D).comp H.g) _ t
  intro y
  change D.p (H.g.f (H.E.i y)) = D.p (H.g.f (H.E.i x))
  rw [H.original,H.original,D.p_i,D.p_i]

theorem section_eq (b : H.E.T.X) : H.g.f (H.E.s b) = D.s (H.param.f b) := by
  let g := H.g.comp (marking H.E)
  let h := (marking D).comp H.param
  have he : g.f H.E.b = h.f H.E.b := by
    change H.g.f (H.E.s H.E.b) = D.s (H.param.f H.E.b)
    rw [← H.E.center,H.original,H.param_center,D.center]
  let G := g.comp (projection H.E)
  let K := h.comp (projection H.E)
  have hu (t : R.curve.C.X) : G.f (H.E.i t) = K.f (H.E.i t) := by
    change g.f (H.E.p (H.E.i t)) = h.f (H.E.p (H.E.i t))
    rw [H.E.p_i,he]
  have ht := congrFun (H.E.eq_of_fiber G.regular K.regular D.stableS G.equivariant K.equivariant hu) (H.E.s b)
  change g.f (H.E.p (H.E.s b)) = h.f (H.E.p (H.E.s b)) at ht
  rw [H.E.section_eq b] at ht
  exact ht

theorem site_eq (j : Fin R.curve.P.card) (t : H.E.S.X) :
    (H.u j.succ).f t = (H.u j.succ).f (H.E.s (H.E.p t)) := by
  apply descends H.E (H.u j.succ) _ t
  intro y
  rw [H.sites,H.sites]
  rfl

end Diagram
end
end ZilberPink.Coordinates.RelativeLine
