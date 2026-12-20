import ZilberPink.ArithmeticLevelBall
import ZilberPink.DefinedOverAlgebraics

/-!
# The projected arithmetic closure on a fixed level is constant near the center
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

/-- Zariski closure of an affine point over the algebraic numbers. -/
def parameterClosure (a : Vec q) : Set (Vec q) :=
  {z | ∀ p : MvPolynomial (Fin q) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    p.eval a = 0 → p.eval z = 0}

theorem parameter_mem (hf : AlgebraicRelationsPersist f) : ∀ᶠ t in 𝓝 0, f t ∈ parameterClosure (f 0) := by
  filter_upwards [hf.simultaneous] with t ht p hp he
  obtain ⟨b,rfl⟩ := Chow.exists_algebraic_lift hp
  rw [← MvPolynomial.eval₂_eq_eval_map] at he ⊢
  exact ht b he

/-- The two inclusions have different proofs. Polynomial relations
at the center persist in the ambient chart. Relations on the nearby
level germ continue back along a connected slice. -/
theorem ArithmeticLeaves.closure_eq (H : ArithmeticLeaves C M)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) :
    ∀ᶠ t in 𝓝 0, M t = M 0 → levelClosure M f t = parameterClosure (f 0) := by
  have ha : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  have hm := parameter_mem (C.relations.of_regular hf)
  filter_upwards [H.continue_zero ha,eventually_eventually_nhds.mpr hm] with t ht hm he
  apply Set.Subset.antisymm
  · intro z hz p hp h₀
    exact hz p hp (hm.mono fun _ hy _ => hy p hp h₀)
  intro z hz p hp hh
  exact hz p hp (ht he p hh)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
