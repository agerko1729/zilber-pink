import ZilberPink.SemisimpleTrace

/-!
# Separating semisimple modules

When there is no nonzero homomorphism between two semisimple
modules, a single algebra element acts as the identity on
the first and as zero on the second.
-/

namespace ZilberPink.Arithmetic

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [IsSemisimpleModule R M] [IsSemisimpleModule R N]

theorem exists_inner_inverse (f : M →ₗ[R] N) :
    ∃ g : N →ₗ[R] M, ∀ x, f (g (f x)) = f x := by
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨k, hk⟩ := IsSemisimpleModule.lifting_property f.rangeRestrict hs LinearMap.id
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property f.range.subtype Subtype.val_injective k
  refine ⟨g, fun x => ?_⟩
  have he : g (f x) = k (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hk (f.rangeRestrict x))

variable (K : Type*) [Field K] [Algebra K R] [Module K M] [Module K N]
  [IsScalarTower K R M] [IsScalarTower K R N] [Module.Finite K M] [Module.Finite K N]

include K in
/-- Apply Jacobson density to the projection in the double centralizer. -/
theorem exists_action_separator (h : ∀ f : M →ₗ[R] N, f = 0) :
    ∃ a : R, (∀ x : M, a • x = x) ∧ (∀ y : N, a • y = 0) := by
  classical
  have h' (g : N →ₗ[R] M) : g = 0 := by
    obtain ⟨f, hf⟩ := exists_inner_inverse g
    rw [h f] at hf
    exact LinearMap.ext fun y => by simpa using (hf y).symm
  let p : Module.End (Module.End R (M × N)) (M × N) :=
    { toFun := fun x => (x.1, 0)
      map_add' := by simp
      map_smul' := by
        rintro g ⟨x, y⟩
        change ((g (x, y)).1, 0) = g (x, 0)
        have hx : (g (x, 0)).2 = 0 := LinearMap.congr_fun
          (h ((LinearMap.snd R M N).comp (g.comp (LinearMap.inl R M N)))) x
        have hy : (g (0, y)).1 = 0 := LinearMap.congr_fun
          (h' ((LinearMap.fst R M N).comp (g.comp (LinearMap.inr R M N)))) y
        rw [show (x, y) = (x, 0) + (0, y) by simp, map_add]
        exact Prod.ext (by simp [hy]) hx.symm }
  haveI : IsSemisimpleModule R (M × N) := by
    haveI : IsSemisimpleModule R (⊤ : Submodule R (M × N)) := by
      rw [← LinearMap.sup_range_inl_inr]
      exact .sup (.range _) (.range _)
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  let b := Module.finBasis K (M × N)
  obtain ⟨a, ha⟩ := jacobson_density p (Finset.univ.image b)
  have he : (LinearMap.inl K M N).comp (LinearMap.fst K M N) =
      Algebra.lsmul K K (M × N) a :=
    b.ext fun i => ha (b i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  exact ⟨a, fun x => congrArg Prod.fst (LinearMap.congr_fun he (x, 0)).symm,
    fun y => congrArg Prod.snd (LinearMap.congr_fun he (0, y)).symm⟩

end ZilberPink.Arithmetic
