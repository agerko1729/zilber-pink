import ZilberPink.ADBSpan
import ZilberPink.ACZLead
import ZilberPink.ACVFlag

/-!
# Spanning each pure graded piece of the limiting filtration

Each spanning vector lifts with first index p. Its
conjugate lifts with first index w+k-p, where k
is the weight relative to the original weight w.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

open HodgeMinors
variable (D : Chains N) {L : Mat r}

def lifts (a : Fin r → ℤ) (L : Mat r) (k p : ℤ) (u : Vec r) : Prop :=
  ∃ v ∈ step a L p, D.Below k v ∧ (D.project k).mulVec v = u

theorem project_same {k : ℤ} {u v : Vec r} (h : coupled D k u v) :
    (D.project k).mulVec u = (D.project k).mulVec v := by
  apply D.coord_ext
  intro s
  rw [D.project_coord,D.project_coord]
  split
  · rename_i he
    exact eq_coord D h s he.le
  rfl

private theorem piece_of (hB : B.det ≠ 0) {v : Vec r} {p : ℤ}
    (h : ∀ i, B⁻¹.mulVec v i ≠ 0 → a i = p) : v ∈ piece a B p :=
  ⟨_,fun i hi => Classical.byContradiction fun hn => hi (h i hn),
    by rw [mulVec_mulVec,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),one_mulVec]⟩

theorem Relations.spans (h : Relations w a Q B N D.Y) (hl : D.LimitFlag a L B)
    (k : ℤ) (U : Submodule ℂ (Vec r))
    (hU : ∀ p v, lifts D a L k p v → lifts D a L k (w+k-p) (star v) → v ∈ U)
    (v : Vec r) : (D.project k).mulVec v ∈ U := by
  let u := (D.project k).mulVec v
  have he : (D.project k).mulVec u = u := by
    apply D.coord_ext
    intro s
    simp only [u,D.project_coord]
    split <;> rfl
  have hr : SplitLimit.high D k u := by intro s hs; simp [u,D.project_coord,hs.ne]
  change u ∈ U
  rw [← he]
  refine common_span (D.project k).mulVecLin U (coupled D k) (view B N 1) (view B N (-1))
    (fun i => 2*a i-w+0) (fun i => 2*a i-w+2*k)
    (act D w a B 1 0) (act D w a B (-1) (2*k)) (view_zero h.pol.basis 1)
    (fun _ _ hh j => h.advance D hh j) (h.view_act D 1 (by norm_num) 0)
    (h.view_act D (-1) (by norm_num) (2*k)) ?_ u u ⟨hr,hr,fun s _ => by rw [sub_self,map_zero]⟩
  intro x y i hc hx hy
  have hf : (phase N Complex.I).mulVec x ∈ piece a B (a i) := by
    refine piece_of h.pol.basis fun j hj => ?_
    have he := hx j (by simpa only [view,one_mul] using hj)
    change 2*a j-w+0 = 2*a i-w+0 at he
    omega
  have hg : (phase N (-Complex.I)).mulVec y ∈ piece a B (a i-k) := by
    refine piece_of h.pol.basis fun j hj => ?_
    have he := hy j (by simpa only [view,neg_one_mul] using hj)
    change 2*a j-w+2*k = 2*a i-w+0 at he
    omega
  have hv := h.pol.realForm _ _ hg
  rw [star_phase h.n.1,show star (-Complex.I) = Complex.I by simp,
    show w - (a i - k) = w + k - a i by omega] at hv
  change (D.project k).mulVec x ∈ U
  apply hU (a i) _ (hl.lift _ x (piece_le_step le_rfl hf) k)
  rw [project_same D hc,star_project D h.n.1]
  exact hl.lift _ _ (piece_le_step le_rfl hv) k

end
end ZilberPink.Coordinates.SplitLimit
