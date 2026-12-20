import ZilberPink.TotalFamilyVariation

/-! Restriction of the integral atlas to a punctured fiber
recovers the displayed connection, marking and filtration. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

open AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {O : Set E} {P : Finset ℂ}

def includeFiber (hs : s ∈ O) (hp : H.D s = punctured P) (y : Space P) : space H O :=
  ⟨(s,coord y),hs,hp.symm ▸ (show coord y ∈ punctured P from coord_notMem y)⟩

namespace Atlas

variable (D : Atlas H F w a Q Γ O) (hs : s ∈ O) (hp : H.D s = punctured P)

def restriction : Variation (model P) r :=
  D.variation (model P) (includeFiber hs hp)
    ((continuous_const.prodMk (continuous_subtype_val.comp (classicalLine P).symm.continuous)).subtype_mk _)
    (fun _ _ h => analyticAt_const.prod (RealizedFamily.analytic_coord h))

def realize : Realization (D.restriction hs hp) (H.coeff s) where
  C i z := D.frame (includeFiber hs hp i) (s,z)
  det i := D.det (D.covers (includeFiber hs hp i))
  equation i := (D.covers (includeFiber hs hp i)).2.solves (D.fiber s hs).regular (D.fiber s hs).returns hp
  overlap i := by
    let V := D.restriction hs hp
    exact (V.openPatch i i (V.covers i)).mono fun u _ hu => by
      let y := includeFiber hs hp u
      let x := includeFiber hs hp i
      have hy := D.covers y
      change y.val ∈ D.patch x at hu
      change D.frame y y.val * (D.change y x y.val).map (Int.castRingHom ℂ) = D.frame x y.val
      rw [D.cast_change hy hu,comparison,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det hy))]

theorem adapted : FlatForm.Adapted (D.realize hs hp) (fun z => F (s,z)) := by
  intro x p
  let y := includeFiber hs hp x
  have h := D.covers y
  have he (B C : Mat r) : step a (B*C) p = B.mulVec '' step a C p := columnSpace_mul ..
  change (D.frame y y.val).mulVec '' step a (D.hodge y y.val) p = step a (F y.val) p
  rw [←(D.hodge_spec h).2,←he,flags,flat,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det h))]

theorem marked (hx : H.x ∉ P) : (D.realize hs hp).C (of H.x hx) H.x = H.L s :=
  D.initial (includeFiber hs hp (of H.x hx)) rfl

theorem center (hx : H.x ∉ P) : Center H s F ⟨H.x,hx⟩ (D.realize hs hp) :=
  ⟨hp,rfl,(D.marked hs hp hx).symm,D.adapted hs hp⟩

end Atlas
end
end ZilberPink.Fuchsian.TotalFamily
