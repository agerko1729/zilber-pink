import ZilberPink.SpreadCoordinates
import ZilberPink.RelativePuncturesDefs

/-!
# Meeting the two projection opens on the marked fiber

The coordinate map has open image. The pullback of a
nonzero parameter polynomial is still nonzero in the
combined coordinates. Excluding both tests thus leaves an
invariant open that the marked fiber must meet.
-/

namespace ZilberPink.Coordinates.Spread.Data.Chart

open Set Topology Filter PathCover ProjectiveModel MvPolynomial
open scoped Topology

noncomputable section

variable {A : ModelObj} {z : A.X} {D : Data A z} (F : D.Chart)
    (p : PrimeChart.Pol (D.baseDim + D.fiberDim)) (h : PrimeChart.Pol D.baseDim)

def baseOpen : Set D.T.obj.X := D.T.obj.M.projectOpen F.i F.u h

def totalOpen : Set D.S.obj.X :=
  D.S.val ⁻¹' (F.L.U ∩ D.B.M.projectOpen F.k F.q p)

def grid (_F : D.Chart) := relativeOpen p {t | eval t h ≠ 0}

def domain := (F.L.obj.M.project F.k F.q ∘ F.L.obj.M.value) ⁻¹' F.grid p h

theorem isOpen_baseOpen : IsOpen (F.baseOpen h) := D.T.obj.M.isOpen_projectOpen _ _ _

theorem isOpen_totalOpen : IsOpen (F.totalOpen p) :=
  (F.L.isOpen.inter (D.B.M.isOpen_projectOpen _ _ _)).preimage D.S.regular.continuous

theorem isOpen_grid : IsOpen (F.grid p h) := by
  have hc : Continuous (HodgeSum.left : Vec (D.baseDim + D.fiberDim) → Vec D.baseDim) :=
    continuous_pi fun t => continuous_apply (Fin.castAdd D.fiberDim t)
  exact (isOpen_ne_fun (h.continuous_eval.comp hc) continuous_const).inter
    (isOpen_ne_fun p.continuous_eval continuous_const)

theorem grid_mem (x : F.L.obj.X) :
    F.L.obj.M.point x ∈ F.domain p h ↔ F.incl x ∈ F.totalOpen p ∧ D.p (F.incl x) ∈ F.baseOpen h := by
  obtain ⟨hi,he⟩ := F.split x
  change eval (HodgeSum.left (F.L.obj.M.project F.k F.q x)) h ≠ 0 ∧ eval _ p ≠ 0 ↔ _
  rw [he]
  exact ⟨fun hu => ⟨⟨x.property.1,(F.sectionAt x).1,hu.2⟩,hi,hu.1⟩,fun hu => ⟨hu.2.2,hu.1.2.2⟩⟩

theorem exists_point (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (hh : h ≠ 0) (hb : PrimeChart.ArithmeticProjection.Algebraic h) :
    ∃ x : F.domain p h, D.p (F.incl (F.L.obj.M.value x.val)) = D.b := by
  let G := (F.L.U ∩ D.B.M.projectOpen F.k F.q p) ∩ D.proj ⁻¹' D.P.D.M.projectOpen F.i F.u h
  have ho : IsOpen G := (F.L.isOpen.inter (D.B.M.isOpen_projectOpen _ _ _)).inter
    ((D.P.D.M.isOpen_projectOpen _ _ _).preimage D.proj_regular.continuous)
  have hg : ∀ σ, MapsTo (D.stable.act σ) (G ∩ (D.Y : Set D.B.X)) (G ∩ (D.Y : Set D.B.X)) := by
    intro σ x hx
    have ht := F.L.invariant σ ⟨hx.1.1.1,hx.2⟩
    refine ⟨⟨⟨ht.1,D.B.M.mapsTo_projectOpen _ _ _ D.stable ha σ hx.1.1.2⟩,?_⟩,ht.2⟩
    change D.proj (D.stable.act σ x) ∈ D.P.D.M.projectOpen F.i F.u h
    rw [D.proj_equivariant]
    exact D.P.D.M.mapsTo_projectOpen _ _ _ D.P.stable hb σ hx.1.2
  have hn : (G ∩ (D.Y : Set D.B.X)).Nonempty := by
    let Q := rename (Fin.castAdd D.fiberDim) h
    have hq : Q ≠ 0 := fun he => hh (rename_injective _ (Fin.castAdd_injective _ _) (he.trans (map_zero _).symm))
    let w := Classical.choice (inferInstance : Nonempty F.L.obj.X)
    have ht := PrimeChart.frequently_eval_ne (mul_ne_zero hp hq) (F.L.obj.M.project F.k F.q w)
    rw [← F.L.obj.M.project_nhds F.k F.q (F.sectionAt w),frequently_map] at ht
    obtain ⟨x,hx⟩ := ht.exists
    simp only [map_mul,Q,eval_rename,mul_ne_zero_iff] at hx
    let y := F.L.obj.M.value x
    have he := (F.grid_mem p h y).mp ⟨hx.2,hx.1⟩
    exact ⟨F.L.val y,he,y.property.2⟩
  obtain ⟨x,hx⟩ := D.exists_mem_open ho hg hn
  let y : F.L.obj.X := ⟨D.i x,hx.1.1,D.mem_Y x⟩
  exact ⟨⟨F.L.obj.M.point y,(F.grid_mem p h y).mpr hx⟩,rfl⟩

end
end ZilberPink.Coordinates.Spread.Data.Chart
