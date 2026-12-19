import ZilberPink.HorizontalCoverPath
import ZilberPink.AACCover
import ZilberPink.CoverFiberInjection

/-!
# Retracting on a finite-index subgroup through a covering

A map on the total space that restricts to a covering
on the source gives a retraction on path covers. The
subgroup of total loops lifting to loops on the source
acts equivariantly on both path covers.
-/

namespace ZilberPink.PathCover

open Function Set
noncomputable section

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    (i : C(X,S)) (u : C(S,Y)) (x : X)

structure CoverPull where
  H : Subgroup (FundamentalGroup S (i x))
  finite : H.FiniteIndex
  contains : (FundamentalGroup.map i x).range ≤ H
  π : H →* FundamentalGroup X x
  left : ∀ (g : H) a, g.val = FundamentalGroup.map i x a → π g = a
  F : C(Total (i x), Total x)
  commutes : ∀ p, u (i (F p).proj) = u p.proj
  retracts : ∀ p, F (imagePath i p) = p
  equivariant : ∀ (g : H) p, F (deck g.val p) = deck (π g) (F p)

theorem exists_coverPull (hc : IsCoveringMap (u.comp i)) (hf : ((u.comp i) ⁻¹' {u (i x)}).Finite)
    (hX : HasBasis X) (hY : HasBasis Y) : Nonempty (CoverPull i u x) := by
  let f := u.comp i
  let j := FundamentalGroup.map f x
  let k := FundamentalGroup.map u (i x)
  let H := j.range.comap k
  have hj : Injective j := loops_injective_cover hc x
  letI : j.range.FiniteIndex := finite_index_of_finite_fiber hc x hf
  have hh : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,show H = j.range.comap k from rfl,Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := j.range) (K := k.range)).relIndex_ne_zero
  have he (a) : j a = k (FundamentalGroup.map i x a) := DFunLike.congr_fun (loops_comp u i x) a
  have h₁ : (FundamentalGroup.map i x).range ≤ H := by rintro _ ⟨a,rfl⟩; exact ⟨a,he a⟩
  let τ := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h),j.rangeRestrict_surjective⟩
  let π : H →* FundamentalGroup X x := τ.symm.toMonoidHom.comp
    ((k.comp H.subtype).codRestrict j.range fun a => a.property)
  have hπ (g : H) : j (π g) = k g.val := congrArg Subtype.val (τ.apply_symm_apply ⟨k g.val,g.property⟩)
  have hl (g : H) (a) (h : g.val = FundamentalGroup.map i x a) : π g = a := hj (by rw [hπ,h,← he])
  let e := homeoPath f hc x hX hY
  let F : C(Total (i x),Total x) := ⟨e.symm ∘ imagePath u,e.symm.continuous.comp (continuous_imagePath u)⟩
  have hF (p) : imagePath f (F p) = imagePath u p := e.apply_symm_apply _
  refine ⟨⟨H,hh,h₁,π,hl,F,fun p => congrArg Total.proj (hF p),?_,?_⟩⟩
  · rintro ⟨y,c⟩
    apply injective_imagePath f hc x
    rw [hF]
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rfl
  intro g p
  apply injective_imagePath f hc x
  rw [hF,imagePath_deck,imagePath_deck,hF]
  exact congrArg (fun a => deck a (imagePath u p)) (hπ g).symm

end
end ZilberPink.PathCover
