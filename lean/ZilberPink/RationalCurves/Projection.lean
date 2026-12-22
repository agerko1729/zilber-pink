import ZilberPink.ModularCurves.Residual
import ZilberPink.RationalCurves.Finiteness

/-!
# Projections of bidegree at most (1,1)

An irreducible equation cannot specialize to the zero polynomial
on a vertical line. The bilinear form therefore has nonzero determinant.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount
open Polynomial Legendre.AtInfinity Legendre.CuspBalance
noncomputable section

private theorem positive_degree (p : Bivar) (hp : Irreducible p) (he : innerDegree p = p.natDegree)
    {x y : ℂ} (h : PlaneZeros.eval p x y = 0) : 0 < p.natDegree := by
  by_contra! hh
  have hd := degree_le_inner p 0
  have h₁ := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  have h₂ := eq_C_of_natDegree_eq_zero (p:=p.coeff 0) (by omega)
  have ht : p = C (C ((p.coeff 0).coeff 0)) := h₁.trans (congrArg C h₂)
  rw [ht] at h
  simp [PlaneZeros.eval,PlaneZeros.specialize] at h
  exact hp.ne_zero (ht.trans (by rw [h,map_zero,map_zero]))

theorem bilinear_projection (p : Bivar) (hp : Irreducible p) (hd : p.natDegree = 1)
    (he : innerDegree p = 1) :
    ∃ a b c d : ℂ, a*d ≠ b*c ∧ ∀ x y, PlaneZeros.eval p x y = a*x*y+b*x+c*y+d := by
  let a := (p.coeff 1).coeff 1
  let b := (p.coeff 0).coeff 1
  let c := (p.coeff 1).coeff 0
  let d := (p.coeff 0).coeff 0
  have ht (x y : ℂ) : PlaneZeros.eval p x y = a*x*y+b*x+c*y+d := by
    have hq (i) := (degree_le_inner p i).trans_lt (show innerDegree p < 2 by omega)
    have h' : PlaneZeros.eval p x y = (p.map (evalRingHom x)).eval y := by
      simp [PlaneZeros.eval,PlaneZeros.specialize]
    rw [h',eval_eq_sum_range' (natDegree_map_le.trans_lt (show p.natDegree < 2 by omega))]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one,coeff_map]
    change (p.coeff 0).eval x + (p.coeff 1).eval x * y = _
    rw [eval_eq_sum_range' (hq 0),eval_eq_sum_range' (hq 1)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    unfold a b c d
    ring
  refine ⟨a,b,c,d,?_,ht⟩
  intro hf
  have hn (x : ℂ) : ¬∀ y : ℂ, a*x*y+b*x+c*y+d=0 := by
    intro hh
    apply PlaneZeros.specialize_ne_zero (K:=ℂ) (hp.isPrimitive (by omega)) x
    apply Polynomial.funext
    intro y
    rw [eval_zero]
    exact (ht x y).trans (hh y)
  by_cases ha : a = 0
  swap
  · apply hn (-c/a)
    intro y
    field_simp
    linear_combination hf
  have hs : 0 = b*c := by rwa [ha,zero_mul] at hf
  have hc : c ≠ 0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hp.ne_zero
    rw [leadingCoeff,hd]
    ext j
    by_cases hj : j < 2
    · interval_cases j
      · exact h
      exact ha
    rw [coeff_eq_zero_of_natDegree_lt ((degree_le_inner p 1).trans_lt (by omega)),coeff_zero]
  have hb := (mul_eq_zero.mp hs.symm).resolve_right hc
  have hu : innerDegree p ≤ 0 := by
    rw [←Schneider.degree_swap]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [Schneider.swapped_coeff,coeff_zero]
    by_cases hi : 1 < i
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),coeff_zero]
    by_cases h : 1 < j
    · exact coeff_eq_zero_of_natDegree_lt ((degree_le_inner p i).trans_lt (by omega))
    have : j = 1 := by omega
    subst j
    interval_cases i
    · exact hb
    exact ha
  omega

/-- A pair is covered even if some values occur only on the
Zariski closure of the parametrized image. -/
def RationalProjection {k : ℕ} (Y : Subvariety (power k).X) (i j : Fin k) : Prop :=
  ∃ (f : Fin 2 → ComplexRatio) (hd : ∀ l, (f l).den ≠ 0),
    ∀ x ∈ (Y : Set (power k).X),
      into ![invariant x i,invariant x j] ∈ (RationalImage.curve f hd : Set (target 2).X)

theorem linear_projection {k : ℕ} {Y : Subvariety (power k).X} {i j : Fin k}
    (p : Bivar) (hp : Irreducible p) (he : innerDegree p = p.natDegree) (hp' : p.natDegree ≤ 1)
    (hv : ∀ x ∈ (Y : Set (power k).X), PlaneZeros.eval p (invariant x i) (invariant x j) = 0) :
    RationalProjection Y i j := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  have hn := positive_degree p hp he (hv x hx)
  obtain ⟨a,b,c,d,h₁,h₂⟩ := bilinear_projection p hp (by omega) (by omega)
  let Q := -(C b*Polynomial.X+C d)
  let R := C a*Polynomial.X+C c
  have hQ (u : ℂ) : Q.eval u = -(b*u+d) := by simp [Q]
  have hR (u : ℂ) : R.eval u = a*u+c := by simp [R]
  have hcop : IsCoprime Q R := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro u
    by_contra! hh
    change Q.eval u = 0 ∧ R.eval u = 0 at hh
    rw [hQ,hR] at hh
    apply h₁
    linear_combination -a*hh.1 - b*hh.2
  let g : ComplexRatio := ⟨Q,R,hcop⟩
  have hg (x) (hx : x ∈ (Y : Set (power k).X)) : g.value (invariant x i) (invariant x j) := by
    let u := invariant x i
    let v := invariant x j
    have hh := (h₂ u v).symm.trans (hv x hx)
    have ha : R.eval u ≠ 0 := by
      rw [hR]
      intro ha
      apply h₁
      linear_combination a*hh - (a*v+b)*ha
    refine ⟨ha,(eq_div_iff ha).mpr ?_⟩
    change v * R.eval u = Q.eval u
    rw [hR,hQ]
    linear_combination hh
  let f := ![ComplexRatio.polynomial Polynomial.X,g]
  have hd (l : Fin 2) : (f l).den ≠ 0 := by
    fin_cases l
    · exact one_ne_zero
    intro hh
    change g.den = 0 at hh
    exact (hg x hx).1 (by rw [hh,eval_zero])
  refine ⟨f,hd,fun x hx => RationalImage.contains f hd _ ⟨invariant x i,?_⟩⟩
  intro l
  fin_cases l
  · exact (ComplexRatio.value_polynomial ..).mpr (eval_X.symm)
  exact hg x hx

end
end ZilberPink.Legendre.ModularValuation

/-!
# One rational projection suffices

The other coordinates of the curve need not be rational functions.
A finite complement to the affine image is harmless in the height test.
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount HeightGap
noncomputable section

variable {k : ℕ}

namespace RationalImage
theorem height_on_curve (f : Fin k → ComplexRatio) (hd : ∀ i, (f i).den ≠ 0)
    {i j : Fin k} (hi : Moving tupleJ (curve f hd : Set (target k).X) i)
    (hj : Moving tupleJ (curve f hd : Set (target k).X) j)
    (hn : Independent tupleJ (curve f hd : Set (target k).X) i j) :
    MatchedHeight (Values tupleJ (curve f hd : Set (target k).X) i j) := by
  let S : ModelObj := ⟨Space (holes f),2,model (holes f),AffineLine.smooth (holes f)⟩
  let D := whole S.X
  let g := param f
  have hg : S.M.RegularInCharts (target k).M g := regular f hd
  have ht := hg.finite_omitted_of_image_dim D
    ((hg.sdim_imageClosure_le D).trans_eq (AffineLine.sdim_whole (holes f)))
  have he : Transfer (tupleJ ∘ g) (D : Set S.X) tupleJ (curve f hd : Set (target k).X) id :=
    Transfer.closure g closed_constant closed_correspondence (fun _ _ _ => rfl) Subset.rfl ht
  have hu := ComplexRatio.matched_values (u:=tupleJ ∘ g) (A:=(D : Set S.X)) f
    (fun x _ => ⟨coord x,fun l => ⟨(valid f hd _).mp (coord_notMem x) l,congrFun (tupleJ_into _) l⟩⟩)
    (he.move i hi) (he.move j hj) (he.independent i j hn)
  apply hu.finite_extra
  apply (ht.image (fun y => (tupleJ y i,tupleJ y j))).subset
  rintro ⟨a,b⟩ ⟨⟨y,hy,rfl,rfl⟩,hne⟩
  refine ⟨y,⟨hy,?_⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact hne ⟨x,hx,rfl,rfl⟩
end RationalImage

theorem test_of_rational_projection {Y : Subvariety (power k).X} {i j : Fin k}
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (hm : AllMoving Y) (hij : i ≠ j)
    (h : RationalProjection Y i j) : PairTest Y i j := by
  obtain ⟨f,hf,hc⟩ := h
  let C := RationalImage.curve f hf
  let e := ![i,j]
  let g := fun x : (power k).X => into ![invariant x i,invariant x j]
  have he (x : (power k).X) (l : Fin 2) : tupleJ (g x) l = invariant x (e l) := by
    unfold g
    rw [tupleJ_into]
    fin_cases l <;> rfl
  have hu (l : Fin 2) : Moving tupleJ (C : Set (target 2).X) l := by
    rintro ⟨v,hv⟩
    exact hm (e l) ⟨v,fun x hx => (he x l).symm.trans (hv _ (hc x hx))⟩
  have hv : Independent tupleJ (C : Set (target 2).X) 0 1 := by
    obtain ⟨b,hb,hh⟩ := free_of_full hr
    intro N hn
    refine ⟨g b,hc b hb,fun h => hh.2 i j hij ((matched_iff b i j).mpr ⟨N,hn,?_⟩)⟩
    rwa [he,he] at h
  left
  apply finite_match_of_height hd ha hr hm hij
  apply (RationalImage.height_on_curve f hf (hu 0) (hu 1) hv).mono
  rintro _ _ ⟨x,hx,rfl,rfl⟩
  exact ⟨g x,hc x hx,he x 0,he x 1⟩

end
end ZilberPink.Legendre.ModularValuation
