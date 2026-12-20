import ZilberPink.CharacterSlideVertical
import ZilberPink.LowFamilyMeagre

/-! Outside one meagre set of ordered puncture tuples the cyclic test holds for every variation and mark. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.ProjectionPatches Equations.Filtered Equations.Filtered.Exceptional Configuration

variable {P : Finset ℂ} (V : Variation (model P) r) {x : punctured P}

theorem cyclic_at (h : Cyclic V x) (y : punctured P) : Cyclic V y := by
  obtain ⟨e,he⟩ := exists_markSlide x y
  rw [←finite_iff_cyclic] at h ⊢
  refine (h.image (fun χ => χ ∘ e.loops.symm)).subset ?_
  rintro χ ⟨f,hf,hu,hg⟩
  refine ⟨χ ∘ e.loops,⟨(e.trans f).trans e.symm,(he.slide.trans hf).trans he.symm.slide,?_,?_⟩,?_⟩
  · intro t ht
    change e.symm.map (f.map (e.map t)) = t
    rw [he.fixes t ht,hu t ht,he.symm.fixes t ht]
  · intro g
    rw [Change.loops_trans,Change.loops_trans]
    exact (hg _).trans (he.symm.betti _).symm
  exact funext fun g => congrArg χ (e.loops.apply_symm_apply g)

variable {q : ℕ} {w : ℂ}

theorem universal_patch (a : domain q w) :
    ∃ E : Patch (fun t => ((universal q w).X t).P) a q q q, E.D.g E.b = a.val := by
  classical
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp ((open_domain q w).mem_nhds a.property)
  let D : ParameterBall q q := ⟨Metric.ball a.val R,Metric.isOpen_ball,convex_ball _ _,id,id,
    fun _ _ => analyticAt_id,fun _ _ => rfl,fun _ _ => analyticAt_id,fun _ _ => Eventually.of_forall fun _ _ => rfl⟩
  let f := fun t => if h : t ∈ domain q w then (⟨t,h⟩ : domain q w) else a
  have he (b : domain q w) : f b.val = b := by simp [f,b.property]
  have hf (t) (ht : t ∈ D.U) : ContinuousAt f t := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [(open_domain q w).mem_nhds (hr ht)] with u hu
    exact congrArg Subtype.val (he ⟨u,hu⟩)
  have hn (W : Set (Vec q)) (hW : W ∈ 𝓝 a.val) : f '' W ∈ 𝓝 a := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hW] with b hb
    exact ⟨_,hb,he b⟩
  have hd (t) (ht : t ∈ D.U) : deleted id (D.g t) = ((universal q w).X (f t)).P := by
    rw [show f t = ⟨t,hr ht⟩ from he ⟨t,hr ht⟩]
    rfl
  exact ⟨⟨D,a.val,Metric.mem_ball_self hR,id,f,he a,hf,hn,hd⟩,rfl⟩

theorem cyclic_off_low_marked (hw : IsAlgebraic ℚ w) (a : domain q w) (ha : a.val ∉ lowTuples q q)
    (W : Variation (model ((universal q w).X a).P) r) : Cyclic W ((universal q w).X a).w := by
  let D := universal q w
  letI := (open_domain q w).locPathConnectedSpace
  have hp : D.regularPoles := fun t => ⟨q,q,q,⟨(universal_patch t).choose⟩⟩
  obtain ⟨E,hE⟩ := universal_patch a
  apply (cyclic_iff_universal a W).mpr
  exact D.finite_hodge_off_low (x:=a) W (fun _ _ => rfl) (fun _ => hw) hp E (hE.symm ▸ ha)

theorem cyclic_off_low {u : Vec q} (hi : Injective u) (hu : Finset.univ.image u = P)
    (ha : u ∉ lowTuples q q) (x : punctured P) : Cyclic V x := by
  subst P
  let w := defaultMark (Finset.univ.image u)
  let a : domain q w.val := ⟨u,hi,fun i h => w.property (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,h⟩)⟩
  have hf : Cyclic V w := cyclic_off_low_marked (defaultMark_algebraic (Finset.univ.image u)) a ha V
  exact cyclic_at V hf x

/-- The exceptional set is independent of the rank, Hodge type, connection and mark. -/
theorem generic_cyclic (q : ℕ) :
    ∃ S : Set (Vec q), IsMeagre S ∧ ∀ u ∉ S, Injective u → ∀ (P : Finset ℂ), Finset.univ.image u = P →
      ∀ r (V : Variation (model P) r) (x : punctured P), Cyclic V x := by
  refine ⟨lowTuples q q,?_,fun _ hu hi _ he _ V x => cyclic_off_low V hi he hu x⟩
  exact (small_lowTuples q).meagre_preimage continuous_id (fun _ h => h.dense_complement)

end
end ZilberPink.CharacterSlide
