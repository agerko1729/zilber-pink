import ZilberPink.AANLoopChange

/-!
# Descending a Lie isomorphism through a subgroup of finite index

The target representation need not have a rational structure.
Compare the two orders of applying a loop and the isomorphism
on the normal core. Uniqueness on that core gives equivariance
for the entire group.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {F : Type*} [AddCommGroup F] [Module ℂ F]

theorem descend_loop_equivariance (L : Subgroup (FundamentalGroup M.Points (M.point z))) [L.FiniteIndex]
    (τ : FundamentalGroup M.Points (M.point z) →* (F ≃ₗ[ℂ] F)) (b : F → F → F)
    (hτ : ∀ g x y, τ g (b x y) = b (τ g x) (τ g y))
    (f : Vec D.s ≃ₗ[ℂ] F) (hf : ∀ x y, f (D.E.br ℂ x y) = b (f x) (f y))
    (he : ∀ g ∈ L, ∀ v, f ((D.moving.variation.loopChange z g).l.mulVec v) = τ g (f v))
    (g : FundamentalGroup M.Points (M.point z)) (v : Vec D.s) :
    f ((D.moving.variation.loopChange z g).l.mulVec v) = τ g (f v) := by
  let W := D.moving.variation
  let ρ := W.loopChange z
  have hρ : D.E.PreservesBracket (ρ g).l := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact D.transport_preserves_bracket γ
  let u := (ρ g).flatEquiv.trans f
  let w := f.trans (τ g)
  have hu (x y) : u (D.E.br ℂ x y) = b (u x) (u y) := by
    change f ((ρ g).l.mulVec _) = _
    rw [hρ x y,hf]
    rfl
  have hw (x y) : w (D.E.br ℂ x y) = b (w x) (w y) := by
    change τ g (f _) = _
    rw [hf,hτ]
    rfl
  have eq : u = w := by
    apply D.unique_lie_comparison b hu hw (W.index_loopChange z L.normalCore)
    rintro _ ⟨k,hk,rfl⟩
    let j := g*k*g⁻¹
    have hj : j ∈ L := L.normalCore_le (Subgroup.Normal.conj_mem (inferInstance : L.normalCore.Normal) k hk g)
    have h : g*k = j*g := by simp [j]
    refine ⟨τ j, fun x => ?_,fun x => ?_⟩
    · change f ((ρ g).l.mulVec ((ρ k).l.mulVec x)) = τ j (f ((ρ g).l.mulVec x))
      rw [Matrix.mulVec_mulVec, ← RationalChange.mul_l, ← map_mul, h, map_mul,
        RationalChange.mul_l, ← Matrix.mulVec_mulVec]
      exact he j hj _
    change τ g (f ((ρ k).l.mulVec x)) = τ j (τ g (f x))
    rw [he k (L.normalCore_le hk)]
    change (τ g * τ k) (f x) = (τ j * τ g) (f x)
    rw [← map_mul, ← map_mul, h]
  exact DFunLike.congr_fun eq v

end ZilberPink.Coordinates.Variation.MonodromySplit
