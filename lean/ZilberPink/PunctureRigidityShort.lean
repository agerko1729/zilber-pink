import ZilberPink.PunctureRigidityCharacters
import ZilberPink.YFBounded

/-!
# A finite list of character readings for the peripheral condition
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Physical RiemannCover.Inertia Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {P : Finset ℂ} {x : punctured P} (b : MeridianCircuit x n)
    (V : Variation (model P) r)

variable {b V} {S : Set (FundamentalGroup (punctured P) x)}

/-- Countability need only be tested on words of length at most twice the
square of the rank, in any finite alphabet generating the group as a monoid. -/
theorem countable_of_short (hs : S.Finite) (hg : Submonoid.closure S = ⊤)
    (ht : ∀ g ∈ Energy.tests S (2*r^2), (traceValues b V g).Countable)
    (g : FundamentalGroup (punctured P) x) : (traceValues b V g).Countable := by
  let D := Energy.tests S (2*r^2)
  letI : Finite D := (Energy.finite_tests hs _).to_subtype
  let f := fun (ρ : FundamentalGroup (punctured P) x →* Mat r) (u : D) => (ρ u.val).trace
  have he (ρ τ : FundamentalGroup (punctured P) x →* Mat r) (h : f ρ = f τ) :
      (ρ g).trace = (τ g).trace :=
    Energy.trace_eq_of_short ρ τ hg (fun w hw hl => congrFun h ⟨_,w,hw,hl,rfl⟩) g
  have hc : (f '' peripheralClass b V).Countable := by
    refine (countable_univ_pi fun u : D => ht u.val u.property).mono ?_
    rintro _ ⟨ρ,hρ,rfl⟩ u _
    exact ⟨ρ,hρ,rfl⟩
  letI : Countable (f '' peripheralClass b V) := hc.to_subtype
  choose T hT hT' using (show ∀ u : f '' peripheralClass b V, ∃ ρ ∈ peripheralClass b V, f ρ = u.val from
    fun u => u.property)
  refine (countable_range (fun u => (T u g).trace)).mono ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  let u : f '' peripheralClass b V := ⟨f ρ,ρ,hρ,rfl⟩
  exact ⟨u,he _ _ (hT' u)⟩

end
end ZilberPink.ScottMotion
