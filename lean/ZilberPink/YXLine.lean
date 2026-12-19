import ZilberPink.YXPlane
import ZilberPink.YXSheet

/-!
# Axis-parallel segments in a bounded part of the punctured plane
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)
    (P : Finset ℂ) (R ε : ℝ)

def Line (u v : Ω) : Prop :=
  ∃ (γ : ℝ → Ω) (a b : ℝ), |a| ≤ R ∧ |b| ≤ R ∧ γ a = u ∧ γ b = v ∧
    ContinuousOn γ (Icc (-R) R) ∧
    (∀ t ∈ Icc (-R) R, ‖X.z (γ t)‖ ≤ 2 * R ∧ ∀ p ∈ P, ε ≤ dist (X.z (γ t)) p) ∧
    (∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, dist (X.z (γ s)) (X.z (γ t)) = |s - t|)

variable {X P R ε}

theorem line_of_sheet (S : Sheet X) (f : ℝ → ℂ) (hc : Continuous f)
    (hs : ∀ t, f t ∈ S.region) (hn : ∀ t, |t| ≤ R → ‖f t‖ ≤ 2 * R)
    (he : ∀ t p, p ∈ P → ε ≤ dist (f t) p) (hi : ∀ s t, dist (f s) (f t) = |s - t|)
    {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Line X P R ε (S.lift (f a)) (S.lift (f b)) := by
  have hz (t : ℝ) : X.z ((S.lift ∘ f) t) = f t := S.proj _ (hs t)
  refine ⟨S.lift ∘ f, a, b, ha, hb, rfl, rfl, S.cont.comp hc.continuousOn (fun t _ => hs t), ?_, ?_⟩
  · intro t ht
    rw [hz]
    exact ⟨hn t (abs_le.mpr ht), he t⟩
  intro s _ t _
  rw [hz, hz, hi]

namespace Axis

variable (A : Axis)

theorem norm_point_le {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖A.point x y‖ ≤ 2 * R := by
  have h := A.upper (A.point x y) 0
  rw [dist_zero_right, x_point, y_point, show A.x 0 = 0 by simp [Axis.x],
    show A.y 0 = 0 by simp [Axis.y], sub_zero, sub_zero] at h
  linarith only [h, hx, hy]

theorem vertical_dist (x u v : ℝ) : dist (A.point x u) (A.point x v) = |u - v| := by
  apply le_antisymm
  · simpa using A.upper (A.point x u) (A.point x v)
  simpa using A.dy (A.point x u) (A.point x v)

theorem horizontal_dist (y u v : ℝ) : dist (A.point u y) (A.point v y) = |u - v| := by
  apply le_antisymm
  · simpa using A.upper (A.point u y) (A.point v y)
  simpa using A.dx (A.point u y) (A.point v y)

end Axis
end ZilberPink.Energy.Cut
