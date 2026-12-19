import ZilberPink.AOSubtrace
import ZilberPink.AOStabilizer

/-!
# Finite trace orbits descend to subrepresentations

For an indexed family of semisimple representations,
equal characters give intertwining isomorphisms.
There are therefore only finitely many subcharacters
above each ambient character.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K G V W B : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]

theorem finite_subtrace_range (ρ : B → Representation K G V) (σ : B → Representation K G W)
    (hs : ∀ b, (ρ b).IsSemisimpleRepresentation)
    (he : ∀ b, ∃ f : W →ₗ[K] V, Function.Injective f ∧ ∀ g w, f (σ b g w) = ρ b g (f w))
    (ht : (range fun b => repTrace (ρ b)).Finite) : (range fun b => repTrace (σ b)).Finite := by
  let T := fun χ : G → K => {ψ | ∃ b, repTrace (ρ b) = χ ∧ repTrace (σ b) = ψ}
  have hf : ∀ χ ∈ range (fun b => repTrace (ρ b)), (T χ).Finite := by
    rintro _ ⟨a, rfl⟩
    haveI := hs a
    refine (finite_subtraces (W := W) (ρ a)).subset ?_
    rintro _ ⟨b, hb, rfl⟩
    haveI := hs b
    obtain ⟨u, hu⟩ := exists_intertwiner_of_trace (ρ b) (ρ a) (congrFun hb)
    obtain ⟨f, hfi, hfe⟩ := he b
    exact ⟨σ b, u.toLinearMap.comp f, u.injective.comp hfi,
      fun g w => (congrArg u (hfe g w)).trans (hu _ _), rfl⟩
  refine (ht.biUnion hf).subset ?_
  rintro _ ⟨b, rfl⟩
  exact mem_iUnion₂_of_mem (mem_range_self b) ⟨b, rfl, rfl⟩

theorem finite_traceOrbit_subrep (α : B → MulAut G) (ρ : Representation K G V)
    [ρ.IsSemisimpleRepresentation] (σ : Representation K G W)
    (f : W →ₗ[K] V) (hi : Function.Injective f) (he : ∀ g w, f (σ g w) = ρ g (f w))
    (h : (traceOrbit α (repTrace ρ)).Finite) : (traceOrbit α (repTrace σ)).Finite := by
  refine finite_subtrace_range (fun b => ρ.comp (α b).toMonoidHom)
    (fun b => σ.comp (α b).toMonoidHom) ?_ (fun b => ⟨f, hi, fun g => he (α b g)⟩) h
  intro b
  apply semisimple_comp_of_dense
  intro g d v p hp
  obtain ⟨a, rfl⟩ := (α b).surjective g
  exact hp _ (mem_range_self a)

end ZilberPink.Arithmetic
