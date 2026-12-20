import ZilberPink.ArithmeticRetractHorizontal

/-!
# Rectangular horizontal comparisons from Betti markings

This is the noninvertible analogue of the local gauge
construction in ACXFrame.
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat s}
    (V : Variation (model P) r) (W : Variation (model P) s)

def Flat (T : Space P → Rect s r) : Prop :=
  ∀ x, (model P).Near x (fun y => ∃ (hy : y ∈ V.patch x) (hk : y ∈ W.patch x),
    T y * (V.transition (V.covers y) hy).l = (W.transition (W.covers y) hk).l * T x)

variable {V W}

private theorem near_line {x : Space P} {Q : Space P → Prop} (h : (model P).Near x Q) :
    ∀ᶠ z in 𝓝 (coord x), ∃ hz : z ∉ P, Q (of z hz) := by
  have ht := ((model P).eventually_point_iff x (fun y => Q ((model P).value y))).mpr h
  let u : PathCover.punctured P := ⟨coord x,coord_notMem x⟩
  have hh : ∀ᶠ y in 𝓝 u, Q (of y.val y.property) := (classicalLine P).continuous.continuousAt.tendsto.eventually ht
  rw [nhds_subtype_eq_comap] at hh
  obtain ⟨T,hT,he⟩ := mem_comap.mp hh
  filter_upwards [hT,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x)] with z hz hp
  exact ⟨hp,he (show (⟨z,hp⟩ : PathCover.punctured P) ∈ Subtype.val ⁻¹' T from hz)⟩

variable (C : Realization V A) (D : Realization W B) (T : Space P → Rect s r)

def gauge (z : ℂ) : Rect s r :=
  if hz : z ∉ P then D.C (of z hz) z * T (of z hz) * (C.C (of z hz) z)⁻¹ else 0

theorem gauge_coord (x : Space P) :
    gauge C D T (coord x) = D.C x (coord x) * T x * (C.C x (coord x))⁻¹ := by
  rw [gauge,dif_pos (coord_notMem x)]
  rfl

theorem gauge_near (h : Flat V W T) (x : Space P) :
    gauge C D T =ᶠ[𝓝 (coord x)] fun t => D.C x t * T x * (C.C x t)⁻¹ := by
  filter_upwards [near_line ((h x).and ((C.overlap x).and (D.overlap x)))] with t ht
  obtain ⟨hk,⟨hv,hw,hT⟩,hc,hd⟩ := ht
  let y := of t hk
  let a := V.transition (V.covers y) hv
  let b := W.transition (W.covers y) hw
  have he : T y * a.l = b.l * T x := hT
  have hh : C.C y t * a.l = C.C x t := hc hv
  have hh' : D.C y t * b.l = D.C x t := hd hw
  rw [gauge,dif_pos hk,← hh,← hh',Matrix.mul_inv_rev,inv_eq_right_inv a.lv]
  change D.C y t * T y * (C.C y t)⁻¹ = D.C y t * b.l * T x * (a.v * (C.C y t)⁻¹)
  rw [Matrix.mul_assoc (D.C y t) b.l,← he]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc a.l a.v,a.lv,Matrix.one_mul]

theorem gauge_horizontal (h : Flat V W T) : Horizontal P A B (gauge C D T) := by
  intro z hz
  let x := of z hz
  have hg := gauge_near C D T h x
  have hd := derivative_mul (derivative_mul (D.equation x) (hasDerivAt_const (coord x) (T x)))
    (inverse_derivative (C.equation x) (C.det x))
  change HasDerivAt (gauge C D T) (B (coord x) * gauge C D T (coord x) - gauge C D T (coord x) * A (coord x)) (coord x)
  apply (hd.congr_of_eventuallyEq hg).congr_deriv
  simp only [gauge_coord,Matrix.mul_zero,add_zero,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (C.det x)),Matrix.mul_one,sub_eq_add_neg]

theorem gauge_retract (S : Space P → Rect r s) (h : ∀ x, S x * T x = 1) (z : ℂ) (hz : z ∉ P) :
    gauge D C S z * gauge C D T z = 1 := by
  let x := of z hz
  change gauge D C S (coord x) * gauge C D T (coord x) = 1
  simp only [gauge_coord,Matrix.mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det x)),
    ← Matrix.mul_assoc (S x) (T x),h,Matrix.one_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (C.det x))]

end
end ZilberPink.Fuchsian.Retract
