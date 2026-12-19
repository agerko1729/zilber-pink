import ZilberPink.ZNMap
import ZilberPink.YPUniversal

/-!
# A homeomorphism between the based path coverings

The induced map on fundamental groups identifies the
deck actions. Inverse lifts follow by uniqueness.
-/

namespace ZilberPink.PathCover

open Set Function

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem aligned_image {x : X} {y : Y} (f : C(X,Y)) (h : f x = y) :
    ∃ g : Total x → Total y, Continuous g ∧ (∀ p, (g p).proj = f p.proj) ∧ g (point x) = point y := by
  subst y
  exact ⟨imagePath f,continuous_imagePath f,fun _ => rfl,rfl⟩

private theorem left_inverse_of_lifts (hX : HasBasis X) (e : X ≃ₜ Y) {x : X} {y : Y}
    {f : Total x → Total y} {g : Total y → Total x} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ p, (f p).proj = e p.proj) (hq : ∀ p, (g p).proj = e.symm p.proj)
    (hx : f (point x) = point y) (hy : g (point y) = point x) : LeftInverse g f := by
  have he : Total.proj ∘ (g ∘ f) = Total.proj ∘ id := by
    funext p
    simp only [comp_apply,id_eq,hq,hp,e.symm_apply_apply]
  exact congrFun ((isCoveringMap hX x).eq_of_comp_eq (hg.comp hf) continuous_id he (point x)
    ((congrArg g hx).trans hy))

variable (hX : HasBasis X) (hY : HasBasis Y) (e : X ≃ₜ Y) (x : X)

include hX hY in
theorem exists_pathHomeomorph :
    ∃ f : Total x ≃ₜ Total (e x), (f : Total x → Total (e x)) = imagePath ⟨e,e.continuous⟩ := by
  let f : Total x → Total (e x) := imagePath ⟨e,e.continuous⟩
  have hf : Continuous f := continuous_imagePath _
  have hp : ∀ p, (f p).proj = e p.proj := fun _ => rfl
  have hx : f (point x) = point (e x) := rfl
  obtain ⟨g,hg,hq,hy⟩ := aligned_image ⟨e.symm,e.symm.continuous⟩ (e.symm_apply_apply x)
  exact ⟨⟨⟨f,g,left_inverse_of_lifts hX e hf hg hp hq hx hy,
    left_inverse_of_lifts hY e.symm hg hf hq hp hy hx⟩,hf,hg⟩,rfl⟩

include hX hY in
theorem bijective_loops : Bijective (FundamentalGroup.map ⟨e,e.continuous⟩ x) := by
  obtain ⟨f,hf⟩ := exists_pathHomeomorph hX hY e x
  have h (a : FundamentalGroup X x) (p : Total x) :
      f (deck a p) = deck (FundamentalGroup.map ⟨e,e.continuous⟩ x a) (f p) := by
    rw [hf]
    exact imagePath_deck _ _ _
  constructor
  · intro a b hab
    apply deck_injective (point x)
    apply f.injective
    change f (deck a (point x)) = f (deck b (point x))
    rw [h,h,hab]
  · intro b
    let p := point x
    obtain ⟨q,hq⟩ := f.surjective (deck b (f p))
    have he : p.proj = q.proj := by
      apply e.injective
      rw [hf] at hq
      exact (congrArg Total.proj hq).symm
    obtain ⟨a,ha⟩ := deck_transitive p q he
    exact ⟨a,deck_injective (f p) ((h a p).symm.trans ((congrArg f ha).trans hq))⟩

def loopEquiv : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  MulEquiv.ofBijective (FundamentalGroup.map ⟨e,e.continuous⟩ x) (bijective_loops hX hY e x)

end
end ZilberPink.PathCover
