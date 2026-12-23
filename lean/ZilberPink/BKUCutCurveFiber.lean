import ZilberPink.BKUCutCurveProjection
import ZilberPink.ZLCut

/-!
# An arithmetic curve through the transverse intersection

The closed fiber is allowed to contain the hyperplane at infinity.
Every irreducible component through the selected affine point is a
curve, is regular there, and leaves the divisor.
-/

namespace ZilberPink.Coordinates.CutCurve

open Function Filter Set ProjectiveModel
open scoped Topology
noncomputable section

variable {B : ModelObj} {d : ℕ} {j i : Fin B.n} {q : Fin d → Fin B.n}
    {x : B.X} {Y Z : Subvariety B.X}

def fiber (B : ModelObj) (j : Fin B.n) (q : Fin d → Fin B.n) (a : Vec d) : Set B.X :=
  {y | B.M.rep y j ≠ 0 → B.M.chart j y ∘ q = a}

theorem closed_fiber (B : ModelObj) (j : Fin B.n) (q : Fin d → Fin B.n) (a : Vec d) :
    IsClosed (fiber B j q a) := by
  let P := fun k => MvPolynomial.X (q k) - MvPolynomial.C (a k)
  have he : fiber B j q a = ⋂ k, {y | B.M.rep y j ≠ 0 → MvPolynomial.eval (B.M.chart j y) (P k) = 0} := by
    ext y
    simp only [fiber,mem_setOf_eq,mem_iInter,P,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero]
    exact ⟨fun h k hj => congrFun (h hj) k,fun h hj => funext fun k => h k hj⟩
  rw [he]
  exact isClosed_iInter fun k => B.M.isClosed_chart_equation j (P k)

theorem defined_fiber (hb : B.M.StableOverAlgebraics) {a : Vec d} (ha : ∀ l, IsAlgebraic ℚ (a l)) :
    Chow.DefinedOverAlgebraics B.M.chow (fiber B j q a) := by
  apply hb.defined_of_mapsTo (closed_fiber B j q a)
  intro σ y hy hj
  have hj' := (hb.chart_act σ.symm hj).1
  rw [hb.act_symm,Homeomorph.symm_apply_apply] at hj'
  rw [(hb.chart_act σ hj').2,comp_assoc,hy hj']
  exact funext fun l => σ.fix (ha l)

private theorem dimension_pos (hx : x ∈ (Z : Set B.X)) (hj : B.M.rep x j ≠ 0)
    (hd : (d : ℤ) < sdim (whole B.X))
    (hZ : Z ∈ maximalMembers (inside (fiber B j q (B.M.chart j x ∘ q)))) :
    0 < sdim Z := by
  letI := B.M.noetherian
  have hx' : ZilberPink.point x ≤ Z := singleton_subset_iff.mpr hx
  rcases hx'.eq_or_lt with rfl | hl
  · obtain ⟨D,hD,hn,hs⟩ := exists_component_isolation (closed_fiber B j q _) hZ
    have hxD : x ∉ D := fun h => hn (singleton_subset_iff.mpr h)
    let F := fun t => B.M.chart j t ∘ q
    have hf : B.M.GermAnalytic F x :=
      ⟨j,hj,_,Segre.analyticAt_restrict q _,B.M.near_of_forall _ fun _ => rfl⟩
    have hz : B.M.GermAnalytic (fun _ => (0 : Vec 0)) x :=
      ⟨j,hj,_,analyticAt_const,B.M.near_of_forall _ fun _ => rfl⟩
    have h := sdim_le_of_isolated_cut (Y:=whole B.X) (mem_univ x) hf hz
      ((B.M.near_of_isOpen hD.isOpen_compl hxD).mono fun y hy _ he _ =>
        (hs (show y ∈ fiber B j q _ from fun _ => he)).resolve_right hy)
    omega
  exact lt_of_le_of_lt (Int.natCast_nonneg _) (sdim_strictMono B.smooth.1 hl)

private theorem fiber_good {a : Vec d} (hz : (Z : Set B.X) ⊆ fiber B j q a)
    (hi : x ∈ B.M.coordinateTest univ j (Fin.cons i q)) :
    x ∈ B.M.goodCoordinates Z 1 := by
  obtain ⟨A,hA,hV⟩ := (B.M.notMem_collisionClosure_iff isClosed_univ.isLocallyClosed x hi.1).mp hi.2
  refine ⟨j,fun _ => i,hi.1,(B.M.notMem_collisionClosure_iff Z.isClosed.isLocallyClosed x hi.1).mpr ⟨A,hA,?_⟩⟩
  rintro z ⟨hy,ht,hyj,htj,eq,ne⟩
  apply hV z
  refine ⟨mem_univ _,mem_univ _,hyj,htj,?_,ne⟩
  funext b
  exact Fin.cases (congrFun eq 0) (fun k => congrFun ((hz hy hyj).trans (hz ht htj).symm) k) b

private theorem leaves {a : Vec d} (hx : x ∈ (Z : Set B.X)) (hd : 0 < sdim Z)
    (hz : (Z : Set B.X) ⊆ fiber B j q a) (hq : x ∈ B.M.coordinateTest Y j q) :
    ¬ Z ≤ Y := by
  intro h
  obtain ⟨A,hA,hV⟩ := (B.M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x hq.1).mp hq.2
  have hm : x ∈ B.M.goodCoordinates Z 0 := by
    refine ⟨j,Fin.elim0,hq.1,(B.M.notMem_collisionClosure_iff Z.isClosed.isLocallyClosed x hq.1).mpr ⟨A,hA,?_⟩⟩
    rintro z ⟨hy,ht,hyj,htj,_,ne⟩
    exact hV z ⟨h hy,h ht,hyj,htj,(hz hy hyj).trans (hz ht htj).symm,ne⟩
  have ht := B.M.height_le_of_goodCoordinates hx hm
  unfold sdim at hd
  omega

/-- A coordinate fiber transverse to `Y` has a curve component
through `x` that leaves `Y`. The coordinates may be complex. -/
theorem exists_transverse_component (hd : (d : ℤ) < sdim (whole B.X))
    (hq : x ∈ B.M.coordinateTest Y j q)
    (hi : x ∈ B.M.coordinateTest univ j (Fin.cons i q)) :
    ∃ Z ∈ maximalMembers (inside (fiber B j q (B.M.chart j x ∘ q))),
      sdim Z = 1 ∧ x ∈ B.M.goodCoordinates Z (Order.height Z).toNat ∧
      x ∈ (Z : Set B.X) ∧ ¬ Z ≤ Y := by
  letI := B.M.noetherian
  let a := B.M.chart j x ∘ q
  have hc := closed_fiber B j q a
  obtain ⟨Z,hZ,hxZ⟩ := exists_maximal_inside hc (Z:=ZilberPink.point x)
    (singleton_subset_iff.mpr (show x ∈ fiber B j q a from fun _ => rfl))
  have hx' : x ∈ (Z : Set B.X) := hxZ rfl
  have hp := dimension_pos hx' hi.1 (q:=q) hd hZ
  have hm := fiber_good hZ.1 hi
  have hh := B.M.height_le_of_goodCoordinates hx' hm
  have hd' : (Order.height Z).toNat = 1 := by unfold sdim at hp; omega
  exact ⟨Z,hZ,by simp only [sdim,hd',Nat.cast_one],hd'.symm ▸ hm,hx',leaves hx' hp hZ.1 hq⟩

theorem exists_component (hb : B.M.StableOverAlgebraics) (hd : sdim Y + 1 = sdim (whole B.X))
    {D : Set B.X} (hD : IsClosed D) (hn : ¬ (Y : Set B.X) ⊆ D) :
    ∃ (Z : Subvariety B.X) (x : B.X),
      Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ∧ sdim Z = 1 ∧
      x ∈ B.M.goodCoordinates Z (Order.height Z).toNat ∧ x ∈ (Z : Set B.X) ∧
      x ∈ (Y : Set B.X) ∧ x ∉ D ∧ ¬ Z ≤ Y := by
  letI := B.M.noetherian
  obtain ⟨j,q,i,x,hx,hxD,hq,hi,ha⟩ := exists_algebraic_projection hd hD hn
  obtain ⟨Z,hZ,hd',hg,hxZ,hl⟩ := exists_transverse_component
    (by change sdim Y < _; omega) hq hi
  exact ⟨Z,x,hb.component_defined (closed_fiber B j q _) (defined_fiber hb ha) hZ,
    hd',hg,hxZ,hx,hxD,hl⟩

end
end ZilberPink.Coordinates.CutCurve
