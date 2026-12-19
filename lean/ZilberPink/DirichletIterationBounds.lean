import ZilberPink.DirichletWeightedJet

/-!
# Bounded smooth families and composition of their germs
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set
open scoped Topology ContDiff
noncomputable section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E}

theorem parts_prod (l : List E) {f : E → F} {g : E → G} (hf : Smooth f x) (hg : Smooth g x) :
    parts l (fun y => (f y,g y)) x = (parts l f x,parts l g x) := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    have hd : D v (fun y => (f y,g y)) =ᶠ[𝓝 x] fun y => (D v f y,D v g y) :=
      (hf.near.and hg.near).mono fun _ h =>
        DFunLike.congr_fun (h.1.diff.hasFDerivAt.prodMk h.2.diff.hasFDerivAt).fderiv v
    exact (parts_congr l hd).eq_of_nhds.trans (ih (hf.D v) (hg.D v))

theorem parts_translate {f : E → F} (l : List E) (z : E) :
    parts l (fun y => f (y+z)) = fun y => parts l f (y+z) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have he : D v (fun y => f (y+z)) = fun y => D v f (y+z) :=
      funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right z) v
    rw [parts,he,ih]
    rfl

theorem parts_linear {f : F → G} (l : List E) (T : E →L[ℝ] F) (hf : Smooth f (T x)) :
    parts l (f ∘ T) x = parts (l.map T) f (T x) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have he : D v (f ∘ T) =ᶠ[𝓝 x] D (T v) f ∘ T :=
      ((T.continuous.tendsto x).eventually hf.near).mono fun y hy =>
        DFunLike.congr_fun (hy.diff.hasFDerivAt.comp y T.hasFDerivAt).fderiv v
    exact (parts_congr l he).eq_of_nhds.trans (ih (hf.D _))

structure BoundedJets {α : Type*} (f : α → E → F) (x : E) : Prop where
  smooth : ∀ y, Smooth (f y) x
  bounded : ∀ l : List E, ∃ K : Set F, IsCompact K ∧ ∀ y, parts l (f y) x ∈ K

namespace BoundedJets

variable {α β : Type*} {f : α → E → F} {g : α → E → G} (h : BoundedJets f x)

include h in
theorem select (j : β → α) : BoundedJets (fun i => f (j i)) x := by
  refine ⟨fun i => h.smooth (j i),fun l => ?_⟩
  obtain ⟨K,hk,hK⟩ := h.bounded l
  exact ⟨K,hk,fun i => hK (j i)⟩

include h in
theorem directional (v : E) : BoundedJets (fun y => D v (f y)) x :=
  ⟨fun y => (h.smooth y).D v,fun l => h.bounded (v::l)⟩

include h in
theorem prod (k : BoundedJets g x) : BoundedJets (fun i y => (f i y,g i y)) x := by
  refine ⟨fun i => ((h.smooth i).and (k.smooth i)).mono fun _ hp => hp.1.prodMk hp.2,fun l => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bounded l
  obtain ⟨B,hB,hb⟩ := k.bounded l
  refine ⟨A ×ˢ B,hA.prod hB,fun i => ?_⟩
  rw [parts_prod l (h.smooth i) (k.smooth i)]
  exact ⟨ha i,hb i⟩

include h in
theorem linear {y : G} (T : G →L[ℝ] E) (he : T y = x) : BoundedJets (fun i => f i ∘ T) y := by
  subst x
  refine ⟨fun i => ((T.continuous.tendsto y).eventually (h.smooth i)).mono fun _ hp =>
    hp.comp _ T.contDiff.contDiffAt,fun l => ?_⟩
  obtain ⟨K,hk,hK⟩ := h.bounded (l.map T)
  exact ⟨K,hk,fun i => (parts_linear l T (h.smooth i)).symm ▸ hK i⟩

include h in
theorem comp {K : Set F} (hk : IsCompact K) (hK : ∀ i, f i x ∈ K)
    {g : F → G} (hg : ∀ y ∈ K, Smooth g y) : BoundedJets (fun i => g ∘ f i) x := by
  refine ⟨fun i => ?_,fun l => ?_⟩
  · filter_upwards [h.smooth i,(h.smooth i).at.continuousAt.tendsto.eventually (hg _ (hK i))] with y hy ht
    exact ht.comp y hy
  induction l generalizing F with
  | nil =>
    have hc : ContinuousOn g K := fun y hy => (hg y hy).at.continuousAt.continuousWithinAt
    exact ⟨g '' K,hk.image_of_continuousOn hc,fun i => mem_image_of_mem _ (hK i)⟩
  | cons v l ih =>
    let a := fun i y => (f i y,D v (f i) y)
    let b := fun p : F × F => fderiv ℝ g p.1 p.2
    obtain ⟨J,hj,hJ⟩ := h.bounded [v]
    have hp : BoundedJets a x := h.prod (h.directional v)
    have ha : ∀ i, a i x ∈ K ×ˢ J := fun i => ⟨hK i,hJ i⟩
    have hb : ∀ p ∈ K ×ˢ J, Smooth b p := by
      intro p hq
      filter_upwards [(continuous_fst.tendsto p).eventually (hg p.1 hq.1)] with u hu
      exact ((hu.fderiv_right (m := ∞) (by simp)).comp u contDiffAt_fst).clm_apply contDiffAt_snd
    obtain ⟨L,hL,hl⟩ := ih hp (hk.prod hj) ha hb
    refine ⟨L,hL,fun i => ?_⟩
    have ht : D v (g ∘ f i) =ᶠ[𝓝 x] b ∘ a i := by
      filter_upwards [(h.smooth i).near,(h.smooth i).at.continuousAt.tendsto.eventually (hg _ (hK i)).near] with y hy hu
      exact DFunLike.congr_fun (hu.diff.hasFDerivAt.comp y hy.diff.hasFDerivAt).fderiv v
    exact (parts_congr l ht).eq_of_nhds.symm ▸ hl i

include h in
theorem map {g : F → G} (hg : ContDiff ℝ ∞ g) : BoundedJets (fun i => g ∘ f i) x := by
  obtain ⟨K,hk,hK⟩ := h.bounded []
  exact h.comp hk hK (fun _ _ => .of_forall fun _ => hg.contDiffAt)

end BoundedJets
end
end ZilberPink.Energy.Dirichlet.Weighted
