import ZilberPink.MNDescent
import ZilberPink.MNRepresentation
import ZilberPink.MLSmooth

/-!
# Rational equivalence of monodromy from loop traces

Two variations on the same smooth irreducible base with equal
traces on all based loops have rationally isomorphic monodromy
representations. The intertwiner need not respect the filtrations,
the polarizations or the integral lattices.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (z : X)

theorem rank_eq_of_loop_trace
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    r = s := by
  simpa only [transportChange_refl_l, Matrix.trace_one, Fintype.card_fin, Nat.cast_inj] using h (.refl _)

private noncomputable def simultaneousMonodromy : Subgroup (RationalChange r × RationalChange s) where
  carrier := range fun γ : Path (M.point z) (M.point z) => (V.transportChange γ, W.transportChange γ)
  one_mem' := ⟨.refl _, Prod.ext (V.transportChange_refl _) (W.transportChange_refl _)⟩
  mul_mem' := by
    rintro _ _ ⟨γ, rfl⟩ ⟨δ, rfl⟩
    exact ⟨δ.trans γ, Prod.ext (V.transportChange_trans_mul δ γ) (W.transportChange_trans_mul δ γ)⟩
  inv_mem' := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ.symm, Prod.ext (V.transportChange_symm γ) (W.transportChange_symm γ)⟩

private theorem semisimple_of_same_range [IrreducibleSpace X] (hs : M.Smooth)
    {G : Type} [Group G] (A : G →* Mat r) (he : range A = range (V.monodromyMatrices z)) :
    (Arithmetic.matrixRep A).IsSemisimpleRepresentation := by
  haveI := V.semisimple_monodromy hs z
  apply (Arithmetic.semisimple_spanAlgebra_iff _).mpr
  have hf : Arithmetic.spanAlgebra (Arithmetic.matrixRep A) =
      Arithmetic.spanAlgebra (Arithmetic.matrixRep (V.monodromyMatrices z)) := by
    apply Subalgebra.toSubmodule_injective
    rw [Arithmetic.spanAlgebra_eq, Arithmetic.spanAlgebra_eq]
    let f : Mat r → Module.End ℂ (Vec r) := Matrix.toLinAlgEquiv'
    change Submodule.span ℂ (range (f ∘ A)) = Submodule.span ℂ (range (f ∘ V.monodromyMatrices z))
    rw [Set.range_comp, Set.range_comp, he]
  rw [hf]
  exact Arithmetic.semisimple_spanAlgebra _

theorem exists_rationalChange_of_loop_trace [IrreducibleSpace X] (W' : Variation M r) (z : X) (hs : M.Smooth)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W'.transportChange γ).l.trace) :
    ∃ e : RationalChange r,
      ∀ γ : Path (M.point z) (M.point z), e.l * (V.transportChange γ).l = (W'.transportChange γ).l * e.l := by
  let G := V.simultaneousMonodromy W' z
  let A : G →* Mat r := { toFun := fun u => u.val.1.l, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let B : G →* Mat r := { toFun := fun u => u.val.2.l, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let t (γ : Path (M.point z) (M.point z)) : G := ⟨(V.transportChange γ, W'.transportChange γ), γ, rfl⟩
  have ha : range A = range (V.monodromyMatrices z) := by
    ext u
    constructor
    · rintro ⟨⟨_, γ, rfl⟩, rfl⟩
      exact ⟨⟨V.transportChange γ, γ, rfl⟩, rfl⟩
    · rintro ⟨⟨_, γ, rfl⟩, rfl⟩
      exact ⟨t γ, rfl⟩
  have hb : range B = range (W'.monodromyMatrices z) := by
    ext u
    constructor
    · rintro ⟨⟨_, γ, rfl⟩, rfl⟩
      exact ⟨⟨W'.transportChange γ, γ, rfl⟩, rfl⟩
    · rintro ⟨⟨_, γ, rfl⟩, rfl⟩
      exact ⟨t γ, rfl⟩
  haveI := V.semisimple_of_same_range z hs A ha
  haveI := W'.semisimple_of_same_range z hs B hb
  have ht (u : G) : (A u).trace = (B u).trace := by
    rcases u with ⟨_, γ, rfl⟩
    exact h γ
  obtain ⟨e, he⟩ := Arithmetic.exists_intertwiner_of_trace (Arithmetic.matrixRep A) (Arithmetic.matrixRep B)
    (fun u => (Matrix.trace_toLin'_eq _).trans ((ht u).trans (Matrix.trace_toLin'_eq _).symm))
  let T := LinearMap.toMatrix' e.toLinearMap
  have heq (v : Vec r) : T.mulVec v = e v := LinearMap.toMatrix'_mulVec _ v
  have hi : Function.Injective T.mulVec := fun _ _ huv => e.injective (by simpa only [heq] using huv)
  have hd : T.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero
  refine exists_rational_intertwiner _ _ hd fun γ => Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq, heq]
  exact he (t γ) v

end ZilberPink.Coordinates.Variation
