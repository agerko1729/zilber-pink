import ZilberPink.IntegralSpan
import ZilberPink.Period

/-!
# Integral vectors in a rational complex subspace

In the given coordinates stability under every automorphism
of the complex field suffices for integral vectors to span.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

def complexEntries : (Fin r → ℤ) →ₗ[ℤ] Vec r where
  toFun v := fun i => v i
  map_add' v u := by ext i; simp
  map_smul' c v := by ext i; simp [zsmul_eq_mul]

noncomputable def integralPoints (U : Submodule ℂ (Vec r)) : Submodule ℤ (Fin r → ℤ) :=
  (U.restrictScalars ℤ).comap complexEntries

theorem le_of_integralPoints_le {U W : Submodule ℂ (Vec r)}
    (hU : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U) (h : integralPoints U ≤ integralPoints W) :
    U ≤ W := by
  let π : Matrix (Fin r) Unit ℂ →ₗ[ℂ] Vec r :=
    { toFun := fun B i => B i (), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨n, b, _, he, hi⟩ := FixedSpan.integral_basis (U.comap π) (fun σ B hB => hU σ (π B) hB)
  have hs : U.comap π ≤ W.comap π := by
    rw [← he]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hb : b i ∈ U.comap π := he ▸ Submodule.subset_span (Set.mem_range_self i)
    choose v hv using fun j => hi i j ()
    have he' : complexEntries v = π (b i) := funext hv
    change π (b i) ∈ W
    rw [← he']
    exact h (show v ∈ integralPoints U from show complexEntries v ∈ U from he'.symm ▸ hb)
  exact fun v hv => hs (show (fun i _ => v i) ∈ U.comap π from hv)

end ZilberPink.Coordinates
