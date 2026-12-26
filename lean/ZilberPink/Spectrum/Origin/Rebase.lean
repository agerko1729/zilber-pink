import ZilberPink.Spectrum.Presentations.Actions

/-!
# Fixed points beyond bounded shifts

Shifted gains recover the order when volume is strictly increasing.
Consequently the completion separates lattice elements with integrable
tails. An action that fixes the bounded part fixes all such elements.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport Filter
open scoped Topology
variable {α X : Type*} {L : Ultrafilter α} [Lattice X] {T : Shifted L X} {O x y : X}

theorem Tails.eq_of_point_eq (H : T.Tails O x) (J : T.Tails O y) (hv : StrictMono T.v)
    (he : H.point = J.point) : x = y := by
  have h {u v : X} (A : T.Tails O u) (B : T.Tails O v) (hh : A.point = B.point) : v ≤ u := by
    have hk : T.call u v 0 = T.call u u 0 := by rw [A.call_eq B,A.call_eq A,hh]
    rw [call_zero,call_zero,gain,gain,sup_idem,sub_self,sub_eq_zero] at hk
    by_contra hn
    have hlt : u < u ⊔ v := lt_of_le_of_ne le_sup_left (fun h => hn (h ▸ le_sup_right))
    exact (hv hlt).ne' hk
  exact le_antisymm (h J H he.symm) (h H J he)

theorem CallMap.fixes_of_bounded (F : T.CallMap T) (hv : StrictMono T.v)
    (hf : ∀ u : T.Bounded O, F.map u.val = u.val) (H : T.Tails O x) : F.map x = x := by
  have ho : F.map O = O := hf (T.anchor O)
  let J : T.Tails O (F.map x) := ho ▸ F.tails H
  apply J.eq_of_point_eq H hv
  refine tendsto_nhds_unique ?_ H.limit
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp H.limit).congr' (Eventually.of_forall fun n => ?_)
  let u := T.clip O x n
  let A := T.tails_bounded O u
  have h : (T.laws O).law A.point H.point = (T.laws O).law A.point J.point := by
    apply Law.ext_test
    intro t
    apply Asymptotic.const_injective (L : Filter α)
    rw [← A.call_eq H,← A.call_eq J,← F.call u.val x t,hf u]
  have hd := congrArg Law.second h
  rw [RelativeLaws.second,RelativeLaws.second,show A.point = T.clips O x n from T.point_bounded O u] at hd
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd

end ZilberPink.Spectrum.Presentation.Shifted

/-!
## Actions in a fixed completion

Two anchors in the same component give isometrically equivalent
completions. A surjective map preserving all shifted gains thus acts
by a bijective isometry when its image of the anchor has integrable
tails relative to that anchor. See §B3 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport UniformSpace Filter
open scoped Topology
noncomputable section
variable {α X Y : Type*} {L : Ultrafilter α} [Lattice X] [Lattice Y]
    {T : Shifted L X} {S : Shifted L Y} {O P x y : X} {R : Y}

private theorem dense (T : Shifted L X) (O : X) : DenseRange (T.includePoint O) := by
  letI := (T.volume O).metric
  exact Completion.denseRange_coe

namespace Tails
variable (H : T.Tails P O) (A : T.Tails O x) (B : T.Tails O y)

theorem point_congr (h : x = y) : A.point = B.point := by cases h; exact A.point_eq B

theorem law_trans : (T.laws P).law (H.trans A).point (H.trans B).point =
    (T.laws O).law A.point B.point := by
  apply Law.ext_test
  intro t
  apply Asymptotic.const_injective (L : Filter α)
  rw [← call_eq,← call_eq]

private theorem dist_trans : dist (H.trans A).point (H.trans B).point = dist A.point B.point := by
  have h := congrArg Law.second (H.law_trans A B)
  rw [RelativeLaws.second,RelativeLaws.second] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

private def bounded (u : T.Bounded O) := (H.trans (T.tails_bounded O u)).point

private theorem bounded_isometry :
    letI := (T.volume O).metric
    Isometry H.bounded := by
  letI := (T.volume O).metric
  apply Isometry.of_dist_eq
  intro u v
  rw [bounded,bounded,dist_trans,point_bounded,point_bounded]
  exact Completion.dist_eq u v

private def move : T.Complete O → T.Complete P :=
  letI := (T.volume O).metric
  Completion.extension H.bounded

private theorem move_isometry : Isometry H.move := by
  letI := (T.volume O).metric
  exact H.bounded_isometry.completion_extension

private theorem move_point : H.move A.point = (H.trans A).point := by
  letI := (T.volume O).metric
  refine tendsto_nhds_unique (H.move_isometry.continuous.continuousAt.tendsto.comp A.limit) ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp A.limit).congr' (Eventually.of_forall fun n => ?_)
  have h : H.move (T.clips O x n) = H.bounded (T.clip O x n) :=
    Completion.extension_coe H.bounded_isometry.uniformContinuous (T.clip O x n)
  change _ = dist (H.move (T.clips O x n)) (H.trans A).point
  rw [h,bounded,dist_trans,point_bounded]
  rfl

def rebase : T.Complete O ≃ᵢ T.Complete P :=
  IsometryEquiv.mk' H.move H.symm.move (by
    intro u
    refine (dense T P).induction_on u
      (isClosed_eq (H.move_isometry.continuous.comp H.symm.move_isometry.continuous) continuous_id)
      (fun v => ?_)
    rw [← point_bounded,move_point,move_point]
    exact point_eq _ _) H.move_isometry

theorem rebase_point : H.rebase A.point = (H.trans A).point := H.move_point A

theorem rebase_law (u v : T.Complete O) :
    (T.laws P).law (H.rebase u) (H.rebase v) = (T.laws O).law u v := by
  apply Law.ext_test
  intro t
  refine (dense T O).induction_on₂ (p:=fun a b =>
    ((T.laws P).law (H.rebase a) (H.rebase b)).test false t =
      ((T.laws O).law a b).test false t) ?_ (fun x y => ?_) u v
  · exact isClosed_eq (((T.laws P).continuous_test t).comp
      (H.rebase.continuous.prodMap H.rebase.continuous)) ((T.laws O).continuous_test t)
  dsimp only
  rw [← point_bounded,← point_bounded,rebase_point,rebase_point,law_trans]

end Tails

namespace CallMap
variable (F : T.CallMap S) (H : S.Tails R (F.map O))

def rebased : T.Complete O → S.Complete R := H.rebase ∘ F.complete O

theorem rebased_isometry : Isometry (F.rebased H) := H.rebase.isometry.comp (F.isometry O)

theorem rebased_point (A : T.Tails O x) :
    F.rebased H A.point = (H.trans (F.tails A)).point := by
  rw [rebased,Function.comp_apply,complete_point,Tails.rebase_point]

theorem rebased_law (u v : T.Complete O) :
    (S.laws R).law (F.rebased H u) (F.rebased H v) = (T.laws O).law u v := by
  simp only [rebased,Function.comp_apply,Tails.rebase_law,law_complete]

theorem complete_surjective (O : X) (hf : Function.Surjective F.map) :
    Function.Surjective (F.complete O) := by
  intro y
  refine (dense S (F.map O)).induction_on y (F.isometry O).isClosedEmbedding.isClosed_range
    (fun v => ?_)
  obtain ⟨x,hx⟩ := hf v.val
  let B := S.tails_bounded (F.map O) v
  let A : T.Tails O x :=
    ⟨B.f,B.integrable,B.vanishes,fun t ht => by rw [← F.call,hx]; exact B.forward t ht,
      fun t ht => by rw [← F.call,hx]; exact B.reverse t ht⟩
  exact ⟨A.point, (F.complete_point O A).trans (((F.tails A).point_congr B hx).trans
    (S.point_bounded _ _))⟩

def rebasedEquiv (hf : Function.Surjective F.map) : T.Complete O ≃ᵢ S.Complete R where
  toEquiv := Equiv.ofBijective (F.rebased H)
    ⟨(F.rebased_isometry H).injective,H.rebase.surjective.comp (F.complete_surjective O hf)⟩
  isometry_toFun := F.rebased_isometry H

@[simp] theorem rebasedEquiv_apply (hf : Function.Surjective F.map) (u : T.Complete O) :
    F.rebasedEquiv H hf u = F.rebased H u := rfl

def inverseTails (G : S.CallMap T) (hi : Function.LeftInverse G.map F.map) :
    T.Tails O (G.map R) := hi O ▸ G.tails H.symm

theorem rebased_leftInverse (G : S.CallMap T) (hi : Function.LeftInverse G.map F.map)
    (K : T.Tails O (G.map R)) : Function.LeftInverse (G.rebased K) (F.rebased H) := by
  intro v
  refine (dense T O).induction_on v
    (isClosed_eq ((G.rebased_isometry K).continuous.comp (F.rebased_isometry H).continuous) continuous_id)
    (fun u => ?_)
  rw [← point_bounded,rebased_point,rebased_point]
  exact Tails.point_congr _ _ (hi u.val)

theorem rebased_fixed (F : T.CallMap T) (H : T.Tails O (F.map O))
    (hf : ∀ u : T.Bounded O, F.map u.val = u.val) (v : T.Complete O) :
    F.rebased H v = v := by
  refine (dense T O).induction_on v (isClosed_eq (F.rebased_isometry H).continuous continuous_id)
    (fun u => ?_)
  rw [← point_bounded,rebased_point]
  exact Tails.point_congr _ _ (hf u)

end CallMap
end
end ZilberPink.Spectrum.Presentation.Shifted

namespace ZilberPink.Spectrum.Presentation.Family
variable {α : Type*} {l : Filter α} {M : Scales l} {V : α → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem changeMap_surjective (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0) :
    Function.Surjective (changeMap (M:=M) g hg) := by
  have hi i : (g i)⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv,hg]
  have he i : (g i)⁻¹⁻¹ = g i := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg i))
  intro y
  obtain ⟨A,rfl⟩ := (M.calculus V).point_surjective y
  refine ⟨(M.calculus V).point (A.change (fun i => (g i)⁻¹) hi),congrArg (M.calculus V).point ?_⟩
  simpa only [he] using A.change_inv (fun i => (g i)⁻¹) hi (fun i => by rw [he]; exact hg i)

end ZilberPink.Spectrum.Presentation.Family
