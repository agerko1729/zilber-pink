import ZilberPink.ACXInverse
import ZilberPink.ACRMoving
import ZilberPink.YPLine

/-!
# From flat maps of variations to horizontal maps of connections

A realization on the punctured line gives a fundamental matrix
in each local Betti marking. The overlap identity is required
as a germ. The equation is tested at the center of every chart.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {A : ℂ → Mat r} {B : ℂ → Mat s}

structure Realization (V : Variation (model P) r) (A : ℂ → Mat r) where
  C : Space P → ℂ → Mat r
  det : ∀ x, (C x (coord x)).det ≠ 0
  equation : ∀ x, HasDerivAt (C x) (A (coord x) * C x (coord x)) (coord x)
  overlap : ∀ x, (model P).Near x (fun y => ∀ hy : y ∈ V.patch x,
    C y (coord y) * (V.transition (V.covers y) hy).l = C x (coord y))

private theorem near_line {x : Space P} {Q : Space P → Prop} (h : (model P).Near x Q) :
    ∀ᶠ z in 𝓝 (coord x), ∃ hz : z ∉ P, Q (of z hz) := by
  have ht := ((model P).eventually_point_iff x (fun y => Q ((model P).value y))).mpr h
  let u : PathCover.punctured P := ⟨coord x,coord_notMem x⟩
  have hh : ∀ᶠ y in 𝓝 u, Q (of y.val y.property) := (classicalLine P).continuous.continuousAt.tendsto.eventually ht
  rw [nhds_subtype_eq_comap] at hh
  obtain ⟨T,hT,he⟩ := mem_comap.mp hh
  filter_upwards [hT,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x)] with z hz hp
  exact ⟨hp,he (show (⟨z,hp⟩ : PathCover.punctured P) ∈ Subtype.val ⁻¹' T from hz)⟩

namespace Realization

variable (C : Realization V A) (D : Realization W B) (F : Space P → Vec r ≃ₗ[ℂ] Vec s)

noncomputable def gauge (z : ℂ) : Matrix (Fin s) (Fin r) ℂ :=
  if hz : z ∉ P then D.C (of z hz) z * LinearMap.toMatrix' (F (of z hz)).toLinearMap *
    (C.C (of z hz) z)⁻¹ else 0

theorem gauge_coord (x : Space P) :
    C.gauge D F (coord x) = D.C x (coord x) * LinearMap.toMatrix' (F x).toLinearMap * (C.C x (coord x))⁻¹ := by
  rw [gauge,dif_pos (coord_notMem x)]
  rfl

theorem gauge_mulVec (x : Space P) (v : Vec r) :
    (C.gauge D F (coord x)).mulVec ((C.C x (coord x)).mulVec v) = (D.C x (coord x)).mulVec (F x v) := by
  rw [gauge_coord, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.det x)), Matrix.mul_one,
    ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem gauge_horizontal (h : V.RationalFiltered W F) : Horizontal P A B (C.gauge D F) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Space P))
  have hr : r = s := by simpa using (F x₀).finrank_eq
  subst s
  intro z hz
  let x := of z hz
  let L := fun y => LinearMap.toMatrix' (F y).toLinearMap
  apply horizontal_of_frames (L x) (C.equation x) (D.equation x) (C.det x)
  filter_upwards [near_line ((h.local_markings x).and ((C.overlap x).and (D.overlap x)))] with w hw
  obtain ⟨hk,⟨hv,hw,hF⟩,hc,hd⟩ := hw
  let y := of w hk
  let a := V.transition (V.covers y) hv
  let b := W.transition (W.covers y) hw
  have he : L y * a.l = b.l * L x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp only [L,LinearMap.toMatrix'_mulVec]
    exact hF u
  have hh : C.C y w * a.l = C.C x w := hc hv
  have hh' : D.C y w * b.l = D.C x w := hd hw
  change C.gauge D F (coord y) = D.C x w * L x * (C.C x w)⁻¹
  rw [gauge_coord, ← hh, ← hh',Matrix.mul_inv_rev,Matrix.inv_eq_right_inv a.lv]
  change D.C y w * L y * (C.C y w)⁻¹ = D.C y w * b.l * L x * (a.v * (C.C y w)⁻¹)
  rw [mul_assoc (D.C y w) b.l,← he]
  simp only [mul_assoc,← mul_assoc a.l a.v,a.lv,one_mul]

end Realization
end ZilberPink.Fuchsian
