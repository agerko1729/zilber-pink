import ZilberPink.LevelReturnCoarse
import ZilberPink.LevelReturnPoints

/-!
# Fine geometric returns after recentering in a strict low region
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

open SheetReturns Set MvPolynomial RealSampling
variable {V : Set (Vec n)} {E : CoeffField} (N : MaximalSystem L u x) {P : ℕ → Finset (JetRing (n+n))}

theorem exists_fine_region [NumberField E] (hV : ArithmeticPiece E V) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ V ∩ positive (P a)) :
    ∃ (f : JetRing n) (y : ℕ → Vec n) (T : MaximalSystem L u y) (r : ℕ → ℕ),
      N.SeparatedAt 0 y ∧ N.prime =ᶠ[(L : Filter ℕ)] T.prime ∧ (Small L u y → Small L u x) ∧ Subpower L r u ∧
      (∀ᶠ a in (L : Filter ℕ), y a ∈ V ∧ N.region a (insert (normTest f) (P a)) ⊆ V ∩ positive (P a)) ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ a in (L : Filter ℕ), ∀ (j : Fin (dimension T.s) ↪ Fin n)
        (F : T.FineSheet a j (fineRadius u κ a)),
          MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) (N.reached a (insert (normTest f) (P a)) (Real.exp (-(r a:ℝ)))) := by
  obtain ⟨f,_,hl,hproj⟩ := hV.projection N hu id (hx.mono fun _ h => h.1)
  let Q := fun a => insert (normTest f) (P a)
  have hp : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (Q a) := by
    filter_upwards [hproj,hx] with a h hp p he
    rcases Finset.mem_insert.mp he with rfl | he
    · rw [normTest_eval]
      exact sq_pos_of_pos (norm_pos_iff.mpr h.1)
    exact hp.2 _ he
  obtain ⟨y,r,hy,hr,h⟩ := N.exists_reached hu (low_insert hu (low_normTest hu hl) hP) hp
  obtain ⟨T⟩ := exists_maximalSystem hu y
  have ht := hy.prime hu T
  refine ⟨f,y,T,r,hy,ht,?_,hr,?_,?_⟩
  · intro hs
    apply small_of_singleton N hu
    filter_upwards [ht,singleton_of_constants T hu hs.coeff] with a ht hs z hz
    rw [← ht] at hs
    exact (hs _ hz).trans (hs _ (N.chart a).center_mem).symm
  · filter_upwards [hproj,h] with a hp h
    have hs (v) (hv : v ∈ N.region a (Q a)) : eval v f ≠ 0 := by
      have hh := hv.1.1 _ (Finset.mem_insert_self ..)
      rwa [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at hh
    have hv : N.region a (Q a) ⊆ V ∩ positive (P a) := fun z hz =>
      ⟨hp.2 (N.region_subset_open (Q a) f hs hz),fun p hp => hz.1.1 _ (Finset.mem_insert_of_mem hp)⟩
    exact ⟨(hv h.1.target_mem).1,hv⟩
  intro κ hk
  filter_upwards [fineRadius_le hu hk 1 (2*dimension T.s),(subpower_iff_rpow hu).mp hr κ hk,h,ht] with a hnear hr h ht j F
  let R := Real.exp (-(r a:ℝ))
  have hR : 0 < R := Real.exp_pos _
  let U := ball (y a ∘ j) (fineRadius u κ a)
  have hd (v) (hv : v ∈ U) : dist (F.lift v) (y a) ≤ R := by
    have hh := F.lipschitz _ hv _ (mem_ball_self F.pos)
    rw [F.center] at hh
    refine ((hh.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hv).le (by positivity))).trans hnear).trans ?_
    exact Real.exp_le_exp.mpr (by rw [neg_one_mul]; exact neg_le_neg hr)
  have he (v) (hv : v ∈ U) : closedBall (F.lift v) R ⊆ positive (N.regularTests a (Q a)) := by
    intro t ht
    apply h.2
    rw [mem_closedBall]
    refine (dist_triangle t (F.lift v) (y a)).trans ?_
    change _ ≤ 3*R
    linarith [hd v hv,mem_closedBall.mp ht]
  have hh : MapsTo F.lift U (N.region a (Q a)) := by
    intro v hv
    apply (N.region_iff a h.1.source_mem.1.2.2 _ _).mpr
    exact ⟨he v hv (mem_closedBall_self hR.le),ht.symm ▸ F.mem_locus hv⟩
  exact fun v hv => ⟨h.1.trans (F.joins hh hv),he v hv⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
