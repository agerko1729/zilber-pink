import ZilberPink.DisjointCuspPole
import ZilberPink.DisjointCuspSheet

/-!
# A bounded pair on the product of two modular correspondences
-/

namespace ZilberPink.Legendre.DisjointCusp

open Coordinates Set CM.HeckeDegree AffineLine PeriodSquare MvPolynomial
noncomputable section

private theorem both_analytic {z : ℂ} {f g : ℂ → Vec 2} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (P : Pol) : AnalyticAt ℂ (fun t => eval (four (f t) (g t)) P) z := by
  apply AnalyticAt.aeval_mvPolynomial _ P
  intro i
  fin_cases i
  · exact analyticAt_pi_iff.mp hf 0
  · exact analyticAt_pi_iff.mp hf 1
  · exact analyticAt_pi_iff.mp hg 0
  exact analyticAt_pi_iff.mp hg 1

theorem degree_of_curves {G H : Graph} (hg : G.Rational) (hh : H.Rational) {P : Pol} (hp : P ≠ 0)
    (he : ∀ x ∈ G.hull, ∀ y ∈ H.hull, eval (four (jpair x) (jpair y)) P = 0) :
    (∃ m ∈ Ioc 0 (P.degreeOf 1), G.hull ⊆ atDet m) ∨ (∃ n ∈ Ioc 0 (P.degreeOf 3), H.hull ⊆ atDet n) := by
  obtain ⟨m,hm,hm',ha⟩ := exists_sheet (G.dimension_special hg).1 (fun _ hx => Graph.match_of_mem_hull hg hx)
  obtain ⟨n,hn,hn',hb⟩ := exists_sheet (H.dimension_special hh).1 (fun _ hx => Graph.match_of_mem_hull hh hx)
  have h (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) : eval (four (sheet m z) (sheet n w)) P = 0 := by
    refine sheet_extension (f:=fun u => eval (four (sheet m z) u) P) hb
      (fun t ht => both_analytic analyticAt_const (sheet_analytic hn ht) P) ?_ w hw
    intro y hy
    exact sheet_extension (f:=fun u => eval (four u (jpair y)) P) ha
      (fun t ht => both_analytic (sheet_analytic hm ht) analyticAt_const P) (fun x hx => he x hx y hy) z hz
  exact (degree_of_product hm hn hp h).imp (fun he => ⟨m,⟨hm,he⟩,hm'⟩) (fun he => ⟨n,⟨hn,he⟩,hn'⟩)

abbrev quad := plane.product plane
def axes : Fin 4 → quad.X → Space twice :=
  ![fun x => x.fst.fst,fun x => x.fst.snd,fun x => x.snd.fst,fun x => x.snd.snd]

theorem axes_regular (i : Fin 4) : quad.M.RegularInCharts L (axes i) := by
  fin_cases i
  · exact (L.regular_fst L).comp (M.regular_fst M)
  · exact (L.regular_snd L).comp (M.regular_fst M)
  · exact (L.regular_fst L).comp (M.regular_snd M)
  exact (L.regular_snd L).comp (M.regular_snd M)

theorem js_axes (x : quad.X) : TriangleCusp.js axes x = four (jpair x.fst) (jpair x.snd) := by
  funext i
  fin_cases i <;> rfl

def product (G H : Graph) : Subvariety quad.X := M.productVariety M G.variety H.variety

theorem dim_product {G H : Graph} (hg : G.Rational) (hh : H.Rational) : sdim (product G H) = 2 := by
  change sdim (M.productVariety M G.variety H.variety) = 2
  rw [M.sdim_productVariety,(G.dimension_special hg).1,(H.dimension_special hh).1]
  rfl

theorem bounds_products {Y : Subvariety quad.X} (hd : sdim Y ≤ 3)
    (h₁ : ∃ x ∈ (Y : Set quad.X), ¬ PeriodMatch (coord x.fst.fst) (coord x.fst.snd))
    (h₂ : ∃ x ∈ (Y : Set quad.X), ¬ PeriodMatch (coord x.snd.fst) (coord x.snd.snd)) :
    ∃ D : Set quad.X, IsClosed D ∧ ¬ (Y : Set quad.X) ⊆ D ∧ ∀ G H : Graph, G.Rational → H.Rational →
      product G H ≤ Y → (product G H : Set quad.X) ⊆ D := by
  obtain ⟨P,hp,hP⟩ := TriangleCusp.exists_j_relation axes_regular (Y:=Y) (by omega)
  let U := Ioc 0 (P.degreeOf 1)
  let E := Ioc 0 (P.degreeOf 3)
  let a (n : U) := {x : quad.X | x.fst ∈ atDet n.val}
  let b (n : E) := {x : quad.X | x.snd ∈ atDet n.val}
  letI : Finite U := (finite_Ioc ..).to_subtype
  letI : Finite E := (finite_Ioc ..).to_subtype
  have ha (n : U) : IsClosed (a n) ∧ ¬ (Y : Set quad.X) ⊆ a n := by
    refine ⟨(closed_atDet n.property.1).preimage (M.regular_fst M).continuous,fun h => ?_⟩
    obtain ⟨x,hx,hn⟩ := h₁
    exact hn ((IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨_,n.property.1,h hx⟩)
  have hb (n : E) : IsClosed (b n) ∧ ¬ (Y : Set quad.X) ⊆ b n := by
    refine ⟨(closed_atDet n.property.1).preimage (M.regular_snd M).continuous,fun h => ?_⟩
    obtain ⟨x,hx,hn⟩ := h₂
    exact hn ((IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨_,n.property.1,h hx⟩)
  obtain ⟨hD,hdy⟩ := TriangleCusp.bounds_join (TriangleCusp.bounds_union ha) (TriangleCusp.bounds_union hb)
  refine ⟨_,hD,hdy,fun G H hg hh he => ?_⟩
  rcases degree_of_curves hg hh hp (fun x hx y hy => by
    have hz := hP (⟨x,y⟩:quad.X) (he ⟨hx,hy⟩)
    rwa [js_axes] at hz) with ⟨m,hm,hg⟩ | ⟨n,hn,hh⟩
  · exact fun _ hx => Or.inl (mem_iUnion.mpr ⟨⟨m,hm⟩,hg hx.1⟩)
  exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨⟨n,hn⟩,hh hx.2⟩)

end
end ZilberPink.Legendre.DisjointCusp
