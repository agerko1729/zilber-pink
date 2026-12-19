import ZilberPink.AAIPi
import ZilberPink.AADTrace
import ZilberPink.MOSplit
import ZilberPink.AOMatrixOrbit

/-!
# Passing a finite trace orbit to the moving representation

Apply the endomorphism character formula, then use
semisimplicity to control the trace of a subrepresentation.
-/

namespace ZilberPink

open Set Function Arithmetic

theorem Arithmetic.finite_orbit_of_cast {G K L B : Type} [Group G] (α : B → MulAut G)
    {u : G → K} {v : G → L} {f : K → L} (hf : Injective f) (he : ∀ a, f (u a) = v a) :
    (traceOrbit α u).Finite ↔ (traceOrbit α v).Finite := by
  let F := fun g : G → K => f ∘ g
  have hi : Injective F := fun _ _ h => funext fun a => hf (congrFun h a)
  have ht : F '' traceOrbit α u = traceOrbit α v := by
    unfold traceOrbit
    rw [← range_comp]
    exact congrArg range (funext fun b => funext fun a => he (α b a))
  rw [← ht]
  exact ⟨fun h => h.image _,fun h => h.of_finite_image hi.injOn⟩

namespace Coordinates.Variation

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {B : Type} (α : B → MulAut (A.M.Loops z))

theorem piMatrices_separates (V : Variation A.M r) (z : A.X) :
    TraceSeparates (V.piMatrices (A.M.point z)) := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have he : range (V.piMatrices (A.M.point z)) = range (fun j => (R j).map (Int.castRingHom ℂ)) := by
    rw [← V.integerPi_cast_range z ℂ R hR]
    exact congrArg range (funext fun t => (V.integerPiMatrices_cast z t).symm)
  exact (V.integral_monodromy_trace_field A.smooth z ℂ R hR).of_span_eq (congrArg (Submodule.span ℂ) he)

theorem finite_end_orbit (h : (traceOrbit α (matrixTrace (V.piMatrices (A.M.point z)))).Finite) :
    (traceOrbit α (matrixTrace ((V.based A.smooth z).endomorphisms.piMatrices (A.M.point z)))).Finite := by
  let χ := matrixTrace (V.piMatrices (A.M.point z))
  let F := fun (u : A.M.Loops z → ℂ) (a : A.M.Loops z) => u a * u a⁻¹
  have ht (a : A.M.Loops z) : matrixTrace ((V.based A.smooth z).endomorphisms.piMatrices (A.M.point z)) a =
      χ a * χ a⁻¹ := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    change ((V.based A.smooth z).endomorphisms.transportChange γ).l.trace =
      (V.transportChange γ).l.trace * (V.transportChange γ.symm).l.trace
    rw [trace_end_transport,based_loop,based_loop]
  refine (h.image F).subset ?_
  rintro _ ⟨b,rfl⟩
  refine ⟨_,mem_range_self b,funext fun a => ?_⟩
  change χ (α b a) * χ (α b a⁻¹) = _
  rw [map_inv]
  exact (ht _).symm

theorem MonodromySplit.finite_moving_orbit (D : V.MonodromySplit A.smooth z)
    (h : (traceOrbit α (matrixTrace (V.piMatrices (A.M.point z)))).Finite) :
    (traceOrbit α (matrixTrace (D.moving.variation.piMatrices (A.M.point z)))).Finite := by
  let U := (V.based A.smooth z).endomorphisms
  refine finite_traceOrbit_submatrix α _ _ (U.piMatrices_separates z) D.E.A.mulVecLin D.E.injective
    ?_ (finite_end_orbit α h)
  intro a w
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  subst a
  change D.E.A.mulVec ((D.moving.variation.transportChange γ).l.mulVec w) =
    (U.transportChange γ).l.mulVec (D.E.A.mulVec w)
  rw [Matrix.mulVec_mulVec,D.moving.intertwine_transport,Matrix.mulVec_mulVec]

end Coordinates.Variation
end ZilberPink
