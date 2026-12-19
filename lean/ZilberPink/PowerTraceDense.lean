import ZilberPink.PowerTraceTest
import ZilberPink.YFBounded
import ZilberPink.AAIDyadic

/-!
# Short words recover ordinary characters from a power trace criterion
-/

namespace ZilberPink.Tannakian

open Set Arithmetic Trace
noncomputable section

variable {G H B K : Type} [Group G] [Group H] [Field K] [CharZero K] {r m : ℕ}

theorem finite_characters_of_power (ρ : B → G →* Square K r)
    (hm : 0 < m) (hf : (Submodule.span K (range fun b => powerTrace m (ρ b))).FG)
    (u : H →* G) (he : ∀ a b, (∀ g, matrixTrace (ρ a) (u g) = matrixTrace (ρ b) (u g)) →
      matrixTrace (ρ a) = matrixTrace (ρ b))
    {S : Set H} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    (range fun b => matrixTrace (ρ b)).Finite := by
  let P := Energy.tests S (2 * r ^ 2)
  haveI : Finite P := (Energy.finite_tests hS _).to_subtype
  let f := fun (χ : G → K) (x : P) => χ (u x)
  have hi : InjOn f (range fun b => matrixTrace (ρ b)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
    exact he a b (Energy.trace_eq_of_short ((ρ a).comp u) ((ρ b).comp u) hg
      (fun w hw hl => congrFun hab ⟨_,w,hw,hl,rfl⟩))
  apply Set.Finite.of_finite_image _ hi
  refine (Set.Finite.pi fun x : P => finite_values_of_power ρ hm hf (u x)).subset ?_
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩ x _
  exact mem_range_self b

theorem finite_traceOrbit_of_power (α : B → MulAut (Completion G)) (ha : ∀ b, Continuous (α b))
    (τ : Completion G →* Square ℚ_[2] r) (hc : Continuous (matrixTrace τ)) (hm : 0 < m)
    (hf : (Submodule.span ℚ_[2] (traceOrbit α (powerTrace m τ))).FG)
    {S : Set G} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    (traceOrbit α (matrixTrace τ)).Finite := by
  let ρ := fun b => τ.comp (α b).toMonoidHom
  have he : (range fun b => powerTrace m (ρ b)) = traceOrbit α (powerTrace m τ) := by
    unfold traceOrbit
    congr 1
    funext b g
    change (τ (α b (g^m))).trace = _
    rw [map_pow]
    rfl
  rw [← he] at hf
  refine finite_characters_of_power ρ hm hf (eta G) ?_ hS hg
  exact fun a b h => funext (completed_ext (hc.comp (ha a)) (hc.comp (ha b)) h)

end
end ZilberPink.Tannakian
