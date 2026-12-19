import ZilberPink.ScottRigid
import ZilberPink.ScottSimilarity
import ZilberPink.AAIDyadic
import ZilberPink.AOStabilizer
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite trace orbits from Scott's criterion
-/

namespace ZilberPink.Scott

open Set Function Trace Arithmetic
noncomputable section

variable {K G H B : Type} [Group G] [Group H] [TopologicalSpace H]
    [NontriviallyNormedField K] [CompleteSpace K] {r n : ℕ} {ρ : H →* Mat K r}

theorem Irreducible.restrict_dense (hρ : Irreducible ρ) (hc : Continuous ρ)
    (f : G →* H) (hd : DenseRange f) : Irreducible (ρ.comp f) := by
  intro U hU
  apply hρ U
  intro g x hx
  refine closure_minimal ?_ (U.closed_of_finiteDimensional.preimage (hc.matrix_mulVec continuous_const)) (hd g)
  rintro _ ⟨k,rfl⟩
  exact hU k x hx

theorem Circuit.finite_orbit {a : Fin n → G} (c : Circuit a) (f : G →* H) (hd : DenseRange f)
    (hc : Continuous ρ) (hρ : Irreducible ρ) (α : B → MulAut H) (hα : ∀ b, Continuous (α b))
    (hr : ∀ b, ∑ i, codim (ρ (α b (f (a i)))) < 2 * (r*r))
    (hm : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ b, (ρ (α b (f (a i))) ^ m - 1)^r = 0) :
    (traceOrbit α (matrixTrace ρ)).Finite := by
  classical
  let τ := fun b => ρ.comp (α b).toMonoidHom
  have ht (b : B) : Continuous (τ b) := hc.comp (hα b)
  have hi (b : B) : Irreducible ((τ b).comp f) :=
    (hρ.comp _ (α b).surjective).restrict_dense (ht b) f hd
  choose m hp hpow using hm
  choose T hT L hL using fun i => finite_unipotent_power (fun b => τ b (f (a i))) (hp i) (hpow i)
  haveI (i : Fin n) : Finite (T i) := hT i
  let A := fun (b : B) (i : Fin n) => L i b
  let χ := fun b g => matrixTrace ρ (α b g)
  have he (b d : B) (h : A b = A d) : χ b = χ d := by
    obtain ⟨X,hu,hX⟩ := c.similar (τ := (τ b).comp f) (hi d) (hr d)
      (fun i => hL i b d (congrFun h i))
    have h₁ : Continuous (fun g => τ b g * X) := (ht b).matrix_mul continuous_const
    have h₂ : Continuous (fun g => X * τ d g) := continuous_const.matrix_mul (ht d)
    have hh := hd.equalizer h₁ h₂ (funext hX)
    exact funext fun g => trace_eq_of_similar hu (congrFun hh g)
  choose p hp' using fun x : range A => x.property
  refine (finite_range (fun x => χ (p x))).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨⟨A b,mem_range_self b⟩,he _ _ (hp' _)⟩

end
end ZilberPink.Scott
