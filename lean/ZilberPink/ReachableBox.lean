import ZilberPink.ReachableGap
import ZilberPink.SheetReturnsCoarse

/-!
# Coarse sheets in a prescribed region with a path and a depth bound
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}
namespace MaximalSystem
open Metric Set

theorem coord_lower_of_reached {N : MaximalSystem L u x} {a : ℕ} {P : Finset (JetRing (n+n))}
    {w : Vec n} {R : ℝ} (hw : w ∈ N.reached a P R) {i : Fin n}
    (hi : ∀ z ∈ positive P, z i ≠ 0) : R < ‖w i‖ := by
  let z := Function.update w i 0
  have hd : dist z w ≤ ‖w i‖ := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    rcases eq_or_ne j i with rfl | hn
    · simp [z]
    simp [z,hn]
  by_contra! he
  have hh := hw.2 (mem_closedBall.mpr (hd.trans he))
  exact hi z (fun p hp => hh p (Finset.mem_insert_of_mem hp)) (Function.update_self ..)

theorem exists_reachable_box (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (y : ℕ → Vec n) (M : MaximalSystem L u y) (r : ℕ → ℕ), N.SeparatedAt 0 y ∧
      N.prime =ᶠ[(L : Filter ℕ)] M.prime ∧ Subpower L r u ∧
      ∀ s : ℕ → ℕ, Subpower L s u → ∃ (j : Fin (dimension M.s) ↪ Fin n) (D : ℕ → ℕ),
        Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ), ∃ B : M.CoarseBox j a (max (s a) (r a)) (D a),
          MapsTo B.sheet.lift (ball (y a ∘ j) B.radius) (N.reached a (P a) (Real.exp (-(r a:ℝ)))) := by
  obtain ⟨y,r,hy,hr,h⟩ := N.exists_reached hu hP hx
  obtain ⟨M⟩ := exists_maximalSystem hu y
  have hm := hy.prime hu M
  refine ⟨y,M,r,hy,hm,hr,fun s hs => ?_⟩
  obtain ⟨j,_,D,hD,hb⟩ := M.exists_coarseBox hu hy.moderate hy.gap (hs.max hr)
  refine ⟨j,D,hD,?_⟩
  filter_upwards [h,hm,hb] with a h hm hb
  obtain ⟨B⟩ := hb
  let R := Real.exp (-(r a:ℝ))
  have hR : 0 < R := Real.exp_pos _
  let U := ball (y a ∘ j) B.radius
  have hd (v) (hv : v ∈ U) : dist (B.sheet.lift v) (y a) ≤ R := by
    refine (B.near_lift hv).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact_mod_cast le_max_right (s a) (r a)
  have he (v) (hv : v ∈ U) : closedBall (B.sheet.lift v) R ⊆ positive (N.regularTests a (P a)) := by
    intro t ht
    apply h.2
    rw [mem_closedBall]
    refine (dist_triangle t (B.sheet.lift v) (y a)).trans ?_
    change _ ≤ 3*R
    linarith [hd v hv,mem_closedBall.mp ht]
  have hh : MapsTo B.sheet.lift U (N.region a (P a)) := by
    intro v hv
    apply (N.region_iff a h.1.source_mem.1.2.2 _ _).mpr
    exact ⟨he v hv (mem_closedBall_self hR.le),hm.symm ▸ B.sheet.mem_locus hv⟩
  exact ⟨B,fun v hv => ⟨h.1.trans (B.sheet.joins hh hv),he v hv⟩⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
