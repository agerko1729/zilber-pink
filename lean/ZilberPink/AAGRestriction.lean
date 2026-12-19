import ZilberPink.AACCover

/-!
# Restricting a covering along a map surjective on fundamental groups

A path upstairs whose ends lie over the same distinguished point
can be deformed relative to both ends into the restricted covering.
-/

namespace ZilberPink.PathCover

open Set Function Topology Path.Homotopic.Quotient

variable {X Y B W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace W] {p : X → B} {g : Y → W}
  {j : C(Y,X)} {i : C(W,B)}

theorem covering_restriction (hp : IsCoveringMap p) (hj : IsEmbedding j) (hi : IsEmbedding i)
    (he : ∀ y, p (j y) = i (g y)) (hr : range j = p ⁻¹' range i) : IsCoveringMap g := by
  let J := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  let I := hi.toHomeomorph
  have h := ((hp.restrictPreimage (range i)).comp_homeomorph J).homeomorph_comp I.symm
  have eq : I.symm ∘ ((range i).restrictPreimage p ∘ J) = g := by
    funext y
    exact I.symm_apply_eq.mpr (Subtype.ext (he y))
  rwa [eq] at h

theorem path_restriction (hp : IsCoveringMap p) (hg : IsCoveringMap g)
    (he : ∀ y, p (j y) = i (g y)) (hj : Injective j) {w u : Y}
    (hi : Surjective (FundamentalGroup.map i (g w))) (hu : g u = g w)
    (γ : Path (j w) (j u)) :
    ∃ δ : Path w u, mk (δ.map j.continuous) = mk γ := by
  let α := (γ.map hp.continuous).cast (he w).symm ((he u).trans (congrArg i hu)).symm
  obtain ⟨a,ha⟩ := hi (.fromPath (mk α))
  obtain ⟨β,hβ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (mk β) = a at hβ
  subst a
  change mk (β.map i.continuous) = mk α at ha
  let F := hg.liftPath β.toContinuousMap w β.source
  have hF : F 0 = w := hg.liftPath_zero ..
  let P : C(X,B) := ⟨p,hp.continuous⟩
  have hP : P.comp (j.comp F) = (β.map i.continuous).toContinuousMap := by
    ext t
    exact (he (F t)).trans (congrArg i (congrFun (hg.liftPath_lifts β.toContinuousMap w β.source) t))
  have hh : (j.comp F).HomotopicRel γ.toContinuousMap {0,1} := by
    apply (hp.homotopicRel_iff_comp ⟨0, .inl rfl, (congrArg j hF).trans γ.source.symm⟩).mpr
    change (P.comp (j.comp F)).HomotopicRel α.toContinuousMap {0,1}
    rw [hP]
    exact Path.Homotopic.Quotient.eq.mp ha
  have hFu : F 1 = u := by
    obtain ⟨H⟩ := hh
    exact hj ((H.eq_fst 0 (.inr rfl)).symm.trans ((H.eq_snd 0 (.inr rfl)).trans γ.target))
  exact ⟨⟨F,hF,hFu⟩,Path.Homotopic.Quotient.eq.mpr hh⟩

theorem surjective_restriction (hp : IsCoveringMap p) (hg : IsCoveringMap g)
    (he : ∀ y, p (j y) = i (g y)) (hj : Injective j) {w : Y}
    (hi : Surjective (FundamentalGroup.map i (g w))) :
    Surjective (FundamentalGroup.map j w) := by
  intro a
  obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
  obtain ⟨δ,hδ⟩ := path_restriction hp hg he hj hi rfl γ
  exact ⟨.fromPath (mk δ),hδ.trans hγ⟩

theorem pathConnected_restriction (hp : IsCoveringMap p) (hg : IsCoveringMap g)
    (he : ∀ y, p (j y) = i (g y)) (hj : Injective j) {w : Y}
    (hi : Surjective (FundamentalGroup.map i (g w))) [PathConnectedSpace X] [PathConnectedSpace W] :
    PathConnectedSpace Y := by
  have h (y : Y) : Joined w y := by
    let γ := PathConnectedSpace.somePath (g y) (g w)
    let F := hg.liftPath γ.toContinuousMap y γ.source
    have hu : g (F 1) = g w := (congrFun (hg.liftPath_lifts γ.toContinuousMap y γ.source) 1).trans γ.target
    obtain ⟨δ,_⟩ := path_restriction hp hg he hj hi hu (PathConnectedSpace.somePath _ _)
    let η : Path y (F 1) := ⟨F,hg.liftPath_zero ..,rfl⟩
    exact ⟨δ.trans η.symm⟩
  exact ⟨⟨w⟩,fun x y => (h x).symm.trans (h y)⟩

theorem surjective_comp {f : C(X,B)} {w : Y} (hf : Surjective (FundamentalGroup.map f (j w)))
    (hj : Surjective (FundamentalGroup.map j w)) :
    Surjective (FundamentalGroup.map (f.comp j) w) := by
  intro a
  obtain ⟨b,rfl⟩ := hf a
  obtain ⟨c,rfl⟩ := hj b
  obtain ⟨γ,hγ⟩ := mk_surjective c.toPath
  change FundamentalGroup.fromPath (mk γ) = c at hγ
  subst c
  exact ⟨.fromPath (mk γ),rfl⟩

end ZilberPink.PathCover
