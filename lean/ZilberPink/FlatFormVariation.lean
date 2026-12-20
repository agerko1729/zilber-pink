import ZilberPink.FlatFormFrame
import ZilberPink.ACXFrame

/-!
# Gluing the polarization in a global logarithmic realization
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FlatForm

open Matrix LogDegree AffineLine
variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {z : ℂ}

variable {V : Variation (model P) r} (R : Realization V A)

def Q (V : Variation (model P) r) (x : Space P) := (V.Q x).map (algebraMap ℚ ℂ)

def form (t : ℂ) : Mat r :=
  if h : t ∉ P then transform (R.C (of t h) t) (Q V (of t h)) else 0

theorem form_of (ht : z ∉ P) : form R z = transform (R.C (of z ht) z) (Q V (of z ht)) := dif_pos ht

theorem recovered (ht : z ∉ P) :
    (R.C (of z ht) z).transpose * form R z * R.C (of z ht) z = Q V (of z ht) := by
  rw [form_of R ht]
  exact transform_eq _ _ (R.det (of z ht))

private theorem near_line {x : Space P} {Q : Space P → Prop} (h : (model P).Near x Q) :
    ∀ᶠ z in 𝓝 (coord x), ∃ hz : z ∉ P, Q (of z hz) := by
  have ht := ((model P).eventually_point_iff x (fun y => Q ((model P).value y))).mpr h
  let u : PathCover.punctured P := ⟨coord x,coord_notMem x⟩
  have hh : ∀ᶠ y in 𝓝 u, Q (of y.val y.property) := (classicalLine P).continuous.continuousAt.tendsto.eventually ht
  rw [nhds_subtype_eq_comap] at hh
  obtain ⟨T,hT,he⟩ := mem_comap.mp hh
  filter_upwards [hT,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x)] with z hz hp
  exact ⟨hp,he (show (⟨z,hp⟩ : PathCover.punctured P) ∈ Subtype.val ⁻¹' T from hz)⟩

theorem germ (x : Space P) : form R =ᶠ[𝓝 (coord x)] fun z => transform (R.C x z) (Q V x) := by
  filter_upwards [near_line ((V.openPatch _ _ (V.covers x)).and (R.overlap x))] with t ht
  obtain ⟨ht,hy,he⟩ := ht
  let y := of t ht
  let T := V.transition (V.covers y) hy
  have hT : T.l.transpose * Q V y * T.l = Q V x :=
    (pairing_isometry_iff _ _ _).mp (V.isometry y x y (V.covers y) hy)
  have hR : R.C y t * T.l = R.C x t := he hy
  rw [form_of R ht,← hR,← hT,transform_mul _ _ _ T.det_left_ne_zero]

theorem horizontal : Horizontal P A (dual A) (form R) := by
  intro t ht
  let x := of t ht
  have h := (derivative (Q V x) (R.equation x) (R.det x)).congr_of_eventuallyEq (germ R x)
  exact h.congr_deriv (by rw [form_of R ht];rfl)

theorem regular (ha : Fitted P A d) : Fuchsian.Regular P (form R) :=
  (horizontal R).regular_of_logarithmicEnds ha.logarithmicEnds (dual_fitted ha).logarithmicEnds

end FlatForm
end
end ZilberPink.Fuchsian
