import ZilberPink.MotionSitesHomotopy

/-!
# Moving any ordinary mark by a sequence of disk-supported slides
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Metric Energy.Cut unitInterval

private theorem nearby (x : punctured P) :
    ∀ᶠ y in 𝓝 x, ∃ e : Change ⟨P,x⟩ ⟨P,y⟩, MarkSlide e := by
  obtain ⟨r,hr,hp⟩ := Metric.mem_nhds_iff.mp ((isOpen_punctured P).mem_nhds x.property)
  let K := closedBall x.val (r/2)
  have hK : K ⊆ punctured P := (closedBall_subset_ball (half_lt_self hr)).trans hp
  let a := fun (z : punctured P) (_ : Unit) => z.val
  let B : MotionBumps (a x) := ⟨r/2,half_pos hr,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hD : B.disks ⊆ K := iUnion_subset (fun _ => Subset.rfl)
  obtain ⟨S,hS,_,h,_⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  have ha : Continuous a := continuous_pi (fun _ => continuous_subtype_val)
  filter_upwards [ha.continuousAt.eventually hS] with y hy
  obtain ⟨g,hg,_⟩ := exists_diffeomorphism (B.smooth_plane _) (h _ hy)
  have hf (z : ℂ) (hz : z ∉ K) : g z = z := by rw [hg];exact B.outside _ (fun h => hz (hD h))
  have hm (z : ℂ) (hz : z ∈ K) : g z ∈ K := by
    by_contra hn
    have he : g z = z := g.injective (hf _ hn)
    exact hn (he.symm ▸ hz)
  have hfix (p : ℂ) (hp : p ∈ P) : g p = p := hf p (fun h => hK h hp)
  have hi : g '' punctured P = punctured P := by
    rw [punctured,image_compl_eq g.bijective,show g '' (P : Set ℂ) = P from (image_congr hfix).trans (image_id _)]
  let e : Change ⟨P,x⟩ ⟨P,y⟩ := ⟨g,hi,by rw [hg];exact B.moves (a y) ()⟩
  have hs : MeridianOrbit.Slide e := by
    constructor
    · intro p hp
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (show p ∉ K from fun h => hK h hp)] with z hz
      change g z = z+(g p-p)
      rw [hf z hz,hfix p hp,sub_self,add_zero]
    obtain ⟨R,hR⟩ := (isCompact_closedBall x.val (r/2)).isBounded.subset_closedBall (0:ℂ)
    exact ⟨R,fun z hz => hf z (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR h)))⟩
  let H := fun w : I × (punctured P) => (1-(w.1:ℝ)) • w.2.val + (w.1:ℝ) • g w.2.val
  have hc : Continuous H := by unfold H; fun_prop
  have hn (w : I × (punctured P)) : H w ∈ punctured P := by
    by_cases hw : w.2.val ∈ K
    · exact hK (convex_closedBall _ _ hw (hm _ hw) (sub_nonneg.mpr w.1.property.2)
        w.1.property.1 (sub_add_cancel _ _))
    change (1-(w.1:ℝ)) • w.2.val + (w.1:ℝ) • g w.2.val ∈ punctured P
    rw [hf _ hw,←add_smul,sub_add_cancel,one_smul]
    exact w.2.property
  refine ⟨e,markSlide_of_homotopy hs hfix ?_⟩
  exact { toFun := fun w => ⟨H w,hn w⟩
          continuous_toFun := hc.subtype_mk hn
          map_zero_left := fun u => Subtype.ext (show H (0,u) = u.val by simp [H])
          map_one_left := fun u => Subtype.ext (show H (1,u) = g u.val by simp [H]) }

theorem exists_markSlide (x y : punctured P) : ∃ e : Change ⟨P,x⟩ ⟨P,y⟩, MarkSlide e := by
  letI := pathConnected_punctured P
  let A := fun u : punctured P => ∃ e : Change ⟨P,x⟩ ⟨P,u⟩, MarkSlide e
  have h : IsLocallyConstant A := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    filter_upwards [nearby u] with v hv
    obtain ⟨e,he⟩ := hv
    apply propext
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨_,hf.trans he.symm⟩
    rintro ⟨f,hf⟩
    exact ⟨_,hf.trans he⟩
  exact (h.apply_eq_of_preconnectedSpace x y).mp ⟨_,MarkSlide.refl x⟩

end
end ZilberPink.ScottMotion
