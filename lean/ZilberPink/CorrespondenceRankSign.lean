import ZilberPink.CorrespondenceRankPath
import ZilberPink.TransvectionIrreducible

/-!
# A loop changes an elliptic period match by at most a sign
-/

namespace ZilberPink.Legendre

open Coordinates Filter Set Function
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x y : X} {A B : UpperCharts M} {T : Mat 2}

theorem det_transport_one (A : UpperCharts M) (γ : Path (M.point x) (M.point y)) :
    (A.variation.transportChange γ).l.det = 1 := by
  let U := (A.variation.transportChange γ).l
  let a : Vec 2 := ![0,1]
  let b : Vec 2 := ![1,0]
  have h : pairing UpperCharts.form (U.mulVec a) (U.mulVec b) = pairing UpperCharts.form a b :=
    A.variation.transportChange_isometry γ a b
  change U.det = 1
  simp [a,b,UpperCharts.alternating,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h
  rw [Matrix.det_fin_two]
  linear_combination h

variable [IrreducibleSpace X]

theorem MatchGerm.signed_loop (h : MatchGerm A B T x x) (hs : M.Smooth)
    (hn : ¬ M.Near x (fun y => A.value x y = A.value x x)) (ht : T.det ≠ 0)
    (γ : Path (M.point x) (M.point x)) :
    T * (A.variation.transportChange γ).l = (B.variation.transportChange γ).l * T ∨
      T * (A.variation.transportChange γ).l = -(B.variation.transportChange γ).l * T := by
  let U := A.variation.transportChange γ
  let V := B.variation.transportChange γ
  let f := A.value x ∘ M.value
  let g := B.value x ∘ M.value
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  have hh : ∀ᶠ z in 𝓝 (M.point x), Matches T (f z) (g z) := (M.eventually_point_iff x _).mpr h
  have hv : ∀ᶠ z in 𝓝 (M.point x), Matches (V.l * T * U.v) (f z) (g z) :=
    (M.eventually_point_iff x _).mpr (h.along hs γ)
  have hn' : ¬ ∀ᶠ z in 𝓝 (M.point x), f z = f (M.point x) :=
    fun he => hn ((M.eventually_point_iff x _).mp he)
  obtain ⟨c,hc⟩ := Matches.proportional (continuousAt_marked_value A L) hn' ht hh hv
  have he : V.l * T = c • (T * U.l) := by
    rw [← smul_mul_assoc,← hc,mul_assoc,U.vl,mul_one]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,
    det_transport_one B,det_transport_one A,mul_one] at hd
  have hc' : c^2 = (1:ℂ)^2 := by rw [one_pow]; exact mul_right_cancel₀ ht hd.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc' with he' | he'
  · left
    rwa [he',one_smul,eq_comm] at he
  right
  rw [he',neg_one_smul] at he
  rw [neg_mul,he,neg_neg]

end
end ZilberPink.Legendre
