import ZilberPink.YXLine
import ZilberPink.YXVertical

/-!
# Three lifted segments in a cut plane
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)
    (P : Finset ℂ) (R ε : ℝ)

def Access (u v : Ω) : Prop :=
  ∃ p q, Line X P R ε u p ∧ Line X P R ε p q ∧ Line X P R ε q v

namespace Axis

variable (A : Axis) {X P R ε} {s h : ℝ} (S : Sheet X) (hs : S.region = A.safe P s)

include hs

theorem vertical {x u v : ℝ} (he : 0 < ε) (hx : |x| ≤ R) (hg : ∀ p ∈ P, ε ≤ |x - A.x p|)
    (hu : |u| ≤ R) (hv : |v| ≤ R) :
    Line X P R ε (S.lift (A.point x u)) (S.lift (A.point x v)) := by
  refine line_of_sheet S (A.point x) (A.continuous_point continuous_const continuous_id)
    (fun t => ?_) (fun _ ht => A.norm_point_le hx ht) (fun t p hp => ?_) (A.vertical_dist x) hu hv
  · rw [hs]
    intro p hp
    left
    rw [x_point]
    exact sub_ne_zero.mp (abs_pos.mp (he.trans_le (hg p hp)))
  exact (hg p hp).trans (by simpa only [x_point] using A.dx (A.point x t) p)

theorem horizontal (hh : ∀ p ∈ P, s * A.y p < s * h)
    (hk : |h| ≤ R) (hg : ∀ p ∈ P, ε ≤ |h - A.y p|)
    {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    Line X P R ε (S.lift (A.point u h)) (S.lift (A.point v h)) := by
  refine line_of_sheet S (fun x => A.point x h) (A.continuous_point continuous_id continuous_const)
    (fun t => hs.symm ▸ A.level_safe hh t) (fun _ ht => A.norm_point_le ht hk)
    (fun t p hp => ?_) (A.horizontal_dist h) hu hv
  exact (hg p hp).trans (by simpa only [y_point] using A.dy (A.point t h) p)

theorem access (hh : ∀ p ∈ P, s * A.y p < s * h)
    (hk : |h| ≤ R) (hg : ∀ p ∈ P, ε ≤ |h - A.y p|) (he : 0 < ε)
    {z : ℂ} (hz : ‖z‖ ≤ R) (hgz : ∀ p ∈ P, ε ≤ |A.x z - A.x p|)
    {b : ℝ} (hb : |b| ≤ R) (hgb : ∀ p ∈ P, ε ≤ |b - A.x p|) :
    Access X P R ε (S.lift z) (S.lift (A.point b 0)) := by
  have hu := (A.abs_x z).trans hz
  have hv := (A.abs_y z).trans hz
  have h₀ : |(0 : ℝ)| ≤ R := by rw [abs_zero]; exact (norm_nonneg z).trans hz
  refine ⟨_, _, ?_, A.horizontal S hs hh hk hg hu hb, A.vertical S hs he hb hgb hk h₀⟩
  simpa only [point_xy] using A.vertical S hs he hu hgz hv hk

end Axis
end ZilberPink.Energy.Cut
