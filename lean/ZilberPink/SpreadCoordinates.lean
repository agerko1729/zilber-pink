import ZilberPink.PointedSpread
import ZilberPink.CoordinateCover

/-!
# Fixed projection coordinates on a dense open of the spread

An invariant open of the total variety meets the marked fiber
whenever it is nonempty. This follows from the arithmetic
minimality of the total variety.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel Topology Function Filter
open scoped Topology

noncomputable section

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
    (j : Fin n) (q : Fin d → Fin n) (p : PrimeChart.Pol d)

def projectOpen : Set X := {x | M.rep x j ≠ 0 ∧ MvPolynomial.eval (M.project j q x) p ≠ 0}

theorem isOpen_projectOpen : IsOpen (M.projectOpen j q p) := by
  have h := (M.isClosed_chart_equation j (MvPolynomial.rename q p)).isOpen_compl
  convert h using 1
  ext x
  simp only [projectOpen,project,mem_setOf_eq,mem_compl_iff,MvPolynomial.eval_rename,Classical.not_imp]

theorem mapsTo_projectOpen (hs : M.StableOverAlgebraics) (hp : PrimeChart.ArithmeticProjection.Algebraic p)
    (σ : ArithmeticAut) : MapsTo (hs.act σ) (M.projectOpen j q p) (M.projectOpen j q p) := by
  intro x hx
  obtain ⟨h,he⟩ := hs.chart_act σ hx.1
  refine ⟨h,?_⟩
  unfold project
  rw [he,comp_assoc,eval_arithmetic σ _ hp]
  exact (map_ne_zero σ).mpr hx.2

theorem project_isolated {x : X} (h : M.HasSectionAt x j q) :
    ∀ᶠ t in 𝓝 (M.point x), M.project j q (M.value t) = M.project j q x → t = M.point x := by
  obtain ⟨hj,s,_,_,hr⟩ := h
  apply (M.eventually_point_iff x _).mpr
  exact hr.mono fun y hy he =>
    congrArg M.point (M.eq_of_chart_eq hy.1 hj (hy.2.symm.trans ((congrArg s he).trans hr.self.2)))

end ProjectiveModel

namespace Spread.Data

variable {A : ModelObj} {z : A.X} (D : Data A z)

theorem exists_mem_open {U : Set D.B.X} (ho : IsOpen U)
    (hi : ∀ σ, MapsTo (D.stable.act σ) (U ∩ (D.Y : Set D.B.X)) (U ∩ (D.Y : Set D.B.X)))
    (hn : (U ∩ (D.Y : Set D.B.X)).Nonempty) : ∃ x, D.i x ∈ U := by
  by_contra! h
  let W := (D.Y : Set D.B.X) ∩ Uᶜ
  have hw : IsClosed W := D.Y.isClosed.inter ho.isClosed_compl
  have hd : Chow.DefinedOverAlgebraics D.B.M.chow W := by
    apply D.stable.defined_of_mapsTo hw
    intro σ x hx
    have hy := D.stable.mapsTo_envelope D.Z σ hx.1
    refine ⟨hy,fun hh => ?_⟩
    have ht := hi σ.symm ⟨hh,hy⟩
    rw [D.stable.act_symm,(D.stable.act σ).symm_apply_apply] at ht
    exact hx.2 ht.1
  have hz : (D.Z : Set D.B.X) ⊆ W :=
    closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact ⟨D.mem_Y x,h x⟩) hw
  obtain ⟨x,hx,hy⟩ := hn
  exact (D.B.M.arithmeticClosure_minimal hd hz hy).2 hx

abbrev baseDim := (Order.height D.C).toNat

abbrev fiberDim (_D : Data A z) := (Order.height (whole A.X)).toNat

structure Chart where
  i : Fin D.P.D.n
  j : Fin A.ambient.n
  u : Fin D.baseDim → Fin D.P.D.n
  v : Fin D.fiberDim → Fin A.ambient.n
  base : D.P.b ∈ D.P.D.M.coordinateTest D.C i u
  total : D.i z ∈ D.B.M.coordinateTest D.Y (Segre.index i j)
    (Fin.append (fun t => Segre.index (u t) j) (fun t => Segre.index i (v t)))

theorem exists_chart : Nonempty D.Chart := by
  obtain ⟨i,j,u,v,h₁,h₂⟩ := D.mem_split z
  exact ⟨⟨i,j,u,v,h₁,h₂⟩⟩

namespace Chart

variable {D} (F : D.Chart)

def k : Fin D.B.n := Segre.index F.i F.j

def q : Fin (D.baseDim + D.fiberDim) → Fin D.B.n :=
  Fin.append (fun t => Segre.index (F.u t) F.j) (fun t => Segre.index F.i (F.v t))

def L : OpenModel D.B D.stable D.Y where
  U := D.S.U ∩ D.B.M.coordinateTest D.Y F.k F.q
  isOpen := D.S.isOpen.inter (D.B.M.isOpen_coordinateTest _ _ _)
  nonempty := ⟨D.i z,⟨(D.incl z).property.1,F.total⟩,D.mem_Y z⟩
  invariant σ x h := by
    have hs := D.S.invariant σ ⟨h.1.1,h.2⟩
    exact ⟨⟨hs.1,D.stable.mapsTo_coordinateTest (D.stable.mapsTo_envelope D.Z) _ _ σ h.1.2⟩,hs.2⟩
  good _ h := D.S.good ⟨h.1.1,h.2⟩

theorem sectionAt (x : F.L.obj.X) : F.L.obj.M.HasSectionAt x F.k F.q :=
  D.B.M.section_of_coordinateTest F.L.isOpen x D.dimension x.property.1.2

theorem section_base : D.T.obj.M.HasSectionAt D.b F.i F.u :=
  D.P.D.M.section_of_coordinateTest D.T.isOpen D.b rfl F.base

def incl (x : F.L.obj.X) : D.S.obj.X := ⟨x.val,x.property.1.1,x.property.2⟩

theorem same : F.L.obj.M.SameCoordinates D.S.obj.M F.incl :=
  fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem split (x : F.L.obj.X) : D.T.obj.M.rep (D.p (F.incl x)) F.i ≠ 0 ∧
    HodgeSum.left (F.L.obj.M.project F.k F.q x) = D.T.obj.M.project F.i F.u (D.p (F.incl x)) := by
  obtain ⟨hi,hj⟩ := (D.P.D.M.segre_nonzero_iff A.ambient.M).mp (F.sectionAt x).1
  refine ⟨hi,funext fun t => ?_⟩
  simp only [project,HodgeSum.left,comp_apply,q,Fin.append_left]
  exact congrFun (D.P.D.M.segre_chart_col A.ambient.M hj) (F.u t)

end Chart
end Spread.Data
end
end ZilberPink.Coordinates
