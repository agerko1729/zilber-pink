import ZilberPink.AdjointTraceCriterion
import ZilberPink.AAICompletion

/-!
# Finiteness under arbitrary ordinary substitutions and their profinite extensions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic Trace
namespace OrdinaryTrace

variable {Γ G H K L : Type} [Group G] [Group H]
    {α : Γ → MulAut G} {β : Γ → MulAut H} {χ : G → K} {ψ : H → L}

/-- The only properties needed of restriction are injectivity
on this orbit and compatibility of the two lists of functions. -/
theorem restrict_iff (j : G → H) (f : K → L) (hf : Injective f)
    (he : ∀ g a, ψ (β g (j a)) = f (χ (α g a)))
    (hi : InjOn (fun u => u ∘ j) (traceOrbit β ψ)) :
    (traceOrbit β ψ).Finite ↔ (traceOrbit α χ).Finite := by
  let P := fun u : G → K => f ∘ u
  have hj : Injective P := fun a b h => funext fun t => hf (congrFun h t)
  have h : (fun u => u ∘ j) '' traceOrbit β ψ = P '' traceOrbit α χ := by
    rw [traceOrbit,traceOrbit,← range_comp,← range_comp]
    apply congrArg range
    funext g a
    exact he g a
  exact ⟨fun hh => (h ▸ hh.image _).of_finite_image hj.injOn,
    fun hh => (h.symm ▸ hh.image P).of_finite_image hi⟩

def extend (u : MulAut G) : MulAut (Completion G) :=
  MulEquiv.ofBijective (completedMap u.toMonoidHom) ⟨(show
    LeftInverse (completedMap u.symm.toMonoidHom) (completedMap u.toMonoidHom) from
    completed_ext ((completedMap_continuous _).comp (completedMap_continuous _)) continuous_id
      (fun x => by simp)).injective,completedMap_surjective _ u.surjective⟩

theorem extend_continuous (u : MulAut G) : Continuous (extend u) :=
  completedMap_continuous u.toMonoidHom

theorem completed_iff {r : ℕ} (A : G →* Square ℤ r) (α : Γ → MulAut G) :
    (traceOrbit (extend ∘ α) (matrixTrace (dyadic A))).Finite ↔
      (traceOrbit α (fun g => (A g).trace)).Finite := by
  have hc : Continuous (matrixTrace (dyadic A)) :=
    continuous_finsetSum Finset.univ fun i _ => (dyadic_continuous A).matrix_elem i i
  apply restrict_iff (eta G) (fun x : ℤ => (x : ℚ_[2])) Int.cast_injective
  · intro g a
    change (dyadic A (completedMap (α g).toMonoidHom (eta G a))).trace = _
    rw [completedMap_eta,dyadic_eta,← AddMonoidHom.map_trace]
    rfl
  rintro _ ⟨g,rfl⟩ _ ⟨t,rfl⟩ h
  exact funext (completed_ext (hc.comp (extend_continuous (α g))) (hc.comp (extend_continuous (α t))) (congrFun h))

end OrdinaryTrace

theorem Variation.MonodromySplit.finite_integer_moving_iff {X Γ : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {h : M.Smooth} {z : X} (S : V.MonodromySplit h z)
    (α : Γ → MulAut (M.Loops z)) :
    (traceOrbit α (fun g => (S.moving.variation.integerPiMatrices z g).trace)).Finite ↔
      (traceOrbit α (fun g => (V.integerPiMatrices z g).trace)).Finite := by
  rw [← OrdinaryTrace.completed_iff,← OrdinaryTrace.completed_iff]
  exact S.finite_dyadic_moving_iff fun g => OrdinaryTrace.extend_continuous (α g)
end
end ZilberPink.Coordinates
