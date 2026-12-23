import ZilberPink.RationalCurves.Line

/-!
# Reducing period dimension one to a punctured line

Any nonconstant period on a unirational base remains nonconstant
on some punctured line. In period dimension one this single slice
carries all but finitely many period values.
-/

namespace ZilberPink.Coordinates.Variation

open AffineLine Set Function
noncomputable section

variable {S : ModelObj} {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {φ : (AffinePrincipal.obj p hp).X → S.X}

open ZilberPink.PathCover.QuadraticSlice in
private theorem join_open (x y : (AffinePrincipal.obj p hp).X) :
    ∃ (P : Finset ℂ) (f : Space P → (AffinePrincipal.obj p hp).X),
      (model P).RegularInCharts (AffinePrincipal.obj p hp).M f ∧ x ∈ range f ∧ y ∈ range f := by
  let u := AffinePrincipal.back p x
  let v := AffinePrincipal.back p y
  let a := v.val - u.val
  let b := endTerm u a v
  refine ⟨poles u a b, mapPlane u a b, regular u a b, ?_, ?_⟩
  · exact ⟨of 0 (zero_valid u a b), (mapPlane_zero u a b).trans (AffinePrincipal.into_back p x)⟩
  exact ⟨of 1 (one_valid u a v), (mapPlane_one u a v).trans (AffinePrincipal.into_back p y)⟩

variable (V : Variation S.M r)

/-- Finiteness of source optima after restriction to any punctured
complex line by a regular map. The lines need no common height bound. -/
def FiniteOnLines : Prop :=
  ∀ (P : Finset ℂ) (f : Space P → S.X) (hf : (model P).RegularInCharts S.M f),
    (V.pullback hf).FiniteOptima

theorem FiniteOnLines.of_orbit {s : ℕ} {W : Variation S.M s}
    (h : FiniteOnLines (S := S) W) (he : ∀ Y, V.data.a Y = W.data.a Y) :
    FiniteOnLines (S := S) V := by
  intro P f hf
  refine (h P f hf).shift 0 fun Y => ?_
  rw [(V.pullback_ranks hf S.smooth Y).2, (W.pullback_ranks hf S.smooth Y).2, he, add_zero]

/-- The source of the parametrization is a principal open. Only density
of the parametrization and positive period dimension are used. -/
theorem exists_period_line (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ)
    (hs : DenseRange φ) (hn : V.data.p (whole S.X) ≠ 0) :
    ∃ (P : Finset ℂ) (f : Space P → S.X) (hf : (model P).RegularInCharts S.M f),
      (V.pullback hf).data.p (whole (Space P)) ≠ 0 := by
  let A := AffinePrincipal.obj p hp
  let W := V.pullback hφ
  have hW : W.data.p (whole A.X) ≠ 0 := by
    rw [show W.data.p _ = _ from V.pullback_period hφ S.smooth _,hφ.imageClosure_whole hs]
    exact hn
  let z := Classical.arbitrary A.X
  by_contra! he
  apply hW
  apply W.period_eq_zero_of_chosenPeriodMap_constant (z:=z) le_rfl
  intro x _ y _
  obtain ⟨P,l,hl,⟨u,rfl⟩,⟨v,rfl⟩⟩ := join_open (p:=p) (hp:=hp) x y
  let U := W.pullback hl
  have hu : U.data.p (whole (Space P)) = 0 := by
    rw [show U = _ from V.pullback_comp_eq (T:=S) (B:=A) (A:=LineProduct.base P)
      hφ hl (hφ.comp hl) rfl]
    exact he _ _ _
  obtain ⟨γ,hγ⟩ := (U.actual_period_eq_iff_path u).mp
    (U.chosenPeriodMap_eq_of_period_zero le_rfl (smooth P) hu u v)
  exact (W.actual_period_eq_iff_path z).mpr ⟨hl.onPath γ, (W.pullback_transportChange hl γ) ▸ hγ⟩

/-- No uniform bound across the slices is required. -/
theorem finite_of_period_lines (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ)
    (hs : DenseRange φ) (hd : V.data.p (whole S.X) ≤ 1)
    (h : ∀ (P : Finset ℂ) (f : Space P → S.X) (hf : (model P).RegularInCharts S.M f),
      (V.pullback hf).data.p (whole (Space P)) ≠ 0 → (V.pullback hf).FiniteOptima) :
    PullbackZilberPink (A:=S) V := by
  apply V.pullbackZilberPink_iff.mpr
  by_cases hz : V.data.p (whole S.X) = 0
  · apply V.finiteOptima_of_orbitSpread
    intro x _ y _
    have he := V.pointOrbitRank_eq_of_chosen (z:=x) le_rfl
      (V.chosenPeriodMap_eq_of_period_zero le_rfl S.smooth hz x y)
    omega
  have ht : 0 ≤ V.data.p (whole S.X) := Int.natCast_nonneg _
  have hp' : V.data.p (whole S.X) = 1 := by omega
  obtain ⟨P,f,hf,hn⟩ := V.exists_period_line hφ hs hz
  exact (V.finiteOptima_iff_nonconstant_one S.smooth hp' hf hn (smooth P)).mpr (h P f hf hn)

end
end ZilberPink.Coordinates.Variation
