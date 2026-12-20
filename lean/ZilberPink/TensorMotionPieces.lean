import ZilberPink.TensorMotionSystem
import ZilberPink.ConjugateTannakaFamily

/-!
# Countable partitions with finite-dimensional coefficient spans
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal ConjugateReturn HodgeSum Tannakian PlaneVariation LogDegree Equations.Filtered
namespace MovingSystem
variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : MovingSystem x r) (T : MovingSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

/-- A countable partition of all marked transports on whose pieces each
matrix coefficient lies in a fixed finite-dimensional function space. -/
def CoefficientsFG {B : Type} (t : B → AdjointMotion.Transport x) : Prop :=
  ∀ j, (Submodule.span ℂ (range fun b => entry (S.actedRep (t b)) j)).FG

def Pieces : Prop :=
  ∃ (I : Type) (_ : Countable I) (c : AdjointMotion.Transport x → I),
    ∀ (i : I) {B : Type} (t : B → AdjointMotion.Transport x), (∀ b, c (t b) = i) → S.CoefficientsFG t

def IntegralRep (x : punctured P) (r : ℕ) :=
  {ρ : FundamentalGroup (punctured P) x →* Mat r // ∀ g i j, ∃ n : ℤ, (n:ℂ) = ρ g i j}

instance : Countable (IntegralRep x r) := by
  obtain ⟨F,hF,hg⟩ := AffineLine.finite_alphabet P x
  haveI : Finite F := hF.to_subtype
  let f := fun (ρ : IntegralRep x r) (g : F) (i j : Fin r) => (ρ.property g.val i j).choose
  have hf : Injective f := by
    intro ρ τ he
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    have h : g ∈ Submonoid.closure F := by rw [hg];exact Submonoid.mem_top _
    induction h using Submonoid.closure_induction with
    | one => rw [map_one,map_one]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
    | mem g hx =>
      apply Matrix.ext
      intro i j
      have hu := congrArg (fun d => d ⟨g,hx⟩ i j) he
      exact (ρ.property g i j).choose_spec.symm.trans
        ((congrArg (fun n : ℤ => (n:ℂ)) hu).trans (τ.property g i j).choose_spec)
  exact hf.countable

theorem pieces_of_integral
    (h : ∀ a, ∃ (ρ : IntegralRep x r) (L : Mat r), ∀ g, S.actedRep a g = L * ρ.val g * L⁻¹) :
    S.Pieces := by
  choose c L he using h
  refine ⟨IntegralRep x r,inferInstance,c,?_⟩
  intro i B t ht j
  let W := Submodule.span ℂ (range (entry i.val))
  have hW : W.FG := Submodule.fg_span (finite_range _)
  refine hW.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  let X := fun g => i.val (if j.1 then g else g⁻¹)
  have hX (k l) : (fun g => X g k l) ∈ W := Submodule.subset_span (mem_range_self (j.1,k,l))
  have he' := he (t b)
  rw [ht b] at he'
  have hk : entry (S.actedRep (t b)) j = fun g => (L (t b) * X g * (L (t b))⁻¹) j.2.1 j.2.2 :=
    funext fun _ => congrArg (fun A : Mat r => A j.2.1 j.2.2) (he' _)
  change entry (S.actedRep (t b)) j ∈ W
  rw [hk]
  exact sandwich_mem W X hX _ _ _ _
end MovingSystem
end
end ZilberPink.Fuchsian
