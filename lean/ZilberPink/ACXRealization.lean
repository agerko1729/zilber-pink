import ZilberPink.ACXFrame
import ZilberPink.ACXEnds
import ZilberPink.ACRFinite

/-!
# Filtered Lie isomorphisms in logarithmic line presentations

The complex comparison matrices need not be algebraic.
The horizontal isomorphism and its inverse are regular
in the two global frames.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}
    {A : ℂ → Mat r} {B : ℂ → Mat s}

namespace Realization

variable (C : Realization V A) (D : Realization W B) (F : Space P → Vec r ≃ₗ[ℂ] Vec s)

noncomputable def filtration (x : Space P) (p : ℤ) : Set (Vec r) :=
  (C.C x (coord x)).mulVec '' step V.label (V.H x x) p

noncomputable def bracket (b : Vec r → Vec r → Vec r) (x : Space P) (v w : Vec r) : Vec r :=
  (C.C x (coord x)).mulVec (b ((C.C x (coord x))⁻¹.mulVec v) ((C.C x (coord x))⁻¹.mulVec w))

theorem surjective (x : Space P) : Function.Surjective (C.C x (coord x)).mulVec := fun v =>
  ⟨(C.C x (coord x))⁻¹.mulVec v,by rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (C.det x)),Matrix.one_mulVec]⟩

theorem bracket_frame (b : Vec r → Vec r → Vec r) (x : Space P) (u v : Vec r) :
    C.bracket b x ((C.C x (coord x)).mulVec u) ((C.C x (coord x)).mulVec v) =
      (C.C x (coord x)).mulVec (b u v) := by
  simp only [bracket,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.det x)),
    Matrix.one_mulVec]

theorem gauge_bracket {b : Vec r → Vec r → Vec r} {c : Vec s → Vec s → Vec s}
    (h : V.FlatBrackets W b c F) (x : Space P) (u v : Vec r) :
    (C.gauge D F (coord x)).mulVec (C.bracket b x u v) =
      D.bracket c x ((C.gauge D F (coord x)).mulVec u) ((C.gauge D F (coord x)).mulVec v) := by
  obtain ⟨a,rfl⟩ := C.surjective x u
  obtain ⟨t,rfl⟩ := C.surjective x v
  rw [bracket_frame,gauge_mulVec,gauge_mulVec,gauge_mulVec,bracket_frame,h.bracket]

theorem gauge_filtration (h : V.RationalFiltered W F) (x : Space P) (p : ℤ) :
    (C.gauge D F (coord x)).mulVec '' C.filtration x p = D.filtration x p := by
  unfold filtration
  rw [← h.steps x p,Set.image_image,Set.image_image]
  exact Set.image_congr fun v _ => C.gauge_mulVec D F x v

theorem gauge_inverse (x : Space P) :
    D.gauge C (fun y => (F y).symm) (coord x) * C.gauge D F (coord x) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨t,rfl⟩ := C.surjective x v
  rw [← Matrix.mulVec_mulVec,gauge_mulVec,gauge_mulVec,LinearEquiv.symm_apply_apply,Matrix.one_mulVec]

theorem gauge_horizontal_inverse (h : V.RationalFiltered W F) :
    Horizontal P B A (D.gauge C (fun y => (F y).symm)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Space P))
  have hr : r = s := by simpa using (F x₀).finrank_eq
  subst s
  have he (z) (hz : z ∉ P) : D.gauge C (fun y => (F y).symm) z * C.gauge D F z = 1 :=
    C.gauge_inverse D F (of z hz)
  have hd (z) (hz : z ∉ P) : (C.gauge D F z).det ≠ 0 := by
    intro hn
    have hh := congrArg Matrix.det (he z hz)
    rw [Matrix.det_mul,hn,mul_zero,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hh : D.gauge C (fun y => (F y).symm) = fun z => (C.gauge D F z)⁻¹ := by
    funext z
    by_cases hz : z ∉ P
    · exact (Matrix.inv_eq_left_inv (he z hz)).symm
    simp only [gauge,dif_neg hz,Matrix.inv_zero]
  rw [hh]
  exact (C.gauge_horizontal D F h).inverse hd

theorem regular_gauges (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) (h : V.RationalFiltered W F) :
    Regular P (C.gauge D F) ∧ Regular P (D.gauge C (fun x => (F x).symm)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  have hr : r = s := by simpa using (F x).finrank_eq
  subst s
  exact ⟨(C.gauge_horizontal D F h).regular_of_logarithmicEnds ha hb,
    (C.gauge_horizontal_inverse D F h).regular_of_logarithmicEnds hb ha⟩

end Realization

variable {z : Space P} {hs : (model P).Smooth} (D : V.MonodromySplit hs z) (E : W.MonodromySplit hs z)
    {U : ℂ → Mat D.s} {T : ℂ → Mat E.s} (C : Realization D.moving.variation U)
    (L : Realization E.moving.variation T)

theorem exists_regular_filtered_lie_iso (hu : LogarithmicEnds P U) (ht : LogarithmicEnds P T)
    (h : D.movingCharacter = E.movingCharacter) :
    ∃ (f : ℂ → Matrix (Fin E.s) (Fin D.s) ℂ) (g : ℂ → Matrix (Fin D.s) (Fin E.s) ℂ),
      Horizontal P U T f ∧ Horizontal P T U g ∧ Regular P f ∧ Regular P g ∧
      ∀ x : Space P, g (coord x) * f (coord x) = 1 ∧ f (coord x) * g (coord x) = 1 ∧
        (∀ p, (f (coord x)).mulVec '' C.filtration x p = L.filtration x p) ∧
        ∀ u v, (f (coord x)).mulVec (C.bracket (D.E.br ℂ) x u v) =
          L.bracket (E.E.br ℂ) x ((f (coord x)).mulVec u) ((f (coord x)).mulVec v) := by
  obtain ⟨F,⟨hf,hr⟩,_⟩ := D.comparison_of_movingCharacter E h
  have h₁ := C.gauge_horizontal L F hr
  have h₂ := C.gauge_horizontal_inverse L F hr
  obtain ⟨hu',ht'⟩ := C.regular_gauges L F hu ht hr
  refine ⟨_,_,h₁,h₂,hu',ht',fun x =>
    ⟨C.gauge_inverse L F x,?_,C.gauge_filtration L F hr x,C.gauge_bracket L F hf x⟩⟩
  exact L.gauge_inverse C (fun y => (F y).symm) x

end ZilberPink.Fuchsian
