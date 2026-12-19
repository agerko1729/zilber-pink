import ZilberPink.TannakianTransport
import ZilberPink.YFBounded
import ZilberPink.AACAlphabet

/-!
# Finitely many ordinary words detect a finite orbit of continuous dyadic characters
-/

namespace ZilberPink.Coordinates.Variation

open Set Arithmetic Trace
noncomputable section

variable {X B : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {x : X} {α : B → MulAut (M.LoopCompletion x)}
    (ha : ∀ b, Continuous (α b))

include ha in
theorem finite_dyadic_iff_short {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔
      ∀ g ∈ Energy.tests S (2 * r ^ 2), (range fun b => matrixTrace (V.dyadicPi x) (α b (eta _ g))).Finite := by
  constructor
  · intro h g _
    exact (h.image (fun χ => χ (eta _ g))).subset (by rintro _ ⟨b,rfl⟩; exact ⟨_,mem_range_self b,rfl⟩)
  intro h
  let P := Energy.tests S (2 * r ^ 2)
  haveI : Finite P := (Energy.finite_tests hS _).to_subtype
  let f := fun (χ : M.LoopCompletion x → ℚ_[2]) (g : P) => χ (eta _ g.val)
  have hi : InjOn f (traceOrbit α (matrixTrace (V.dyadicPi x))) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
    let ρ := fun b => (V.dyadicPi x).comp ((α b).toMonoidHom.comp (eta (M.Loops x)))
    have hc (b) := (V.continuous_matrixTrace x).comp (ha b)
    exact funext (completed_ext (hc a) (hc b) (Energy.trace_eq_of_short (ρ a) (ρ b) hg
      (fun w hw hl => congrFun hab ⟨_,w,hw,hl,rfl⟩)))
  apply Set.Finite.of_finite_image _ hi
  refine (Set.Finite.pi fun g : P => h _ g.property).subset ?_
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩ g _
  exact mem_range_self b

include ha in
theorem finite_dyadic_of_values [IrreducibleSpace X] (hs : M.Smooth)
    (hv : ∀ g : M.Loops x, (range fun b => matrixTrace (V.dyadicPi x) (α b (eta _ g))).Finite) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
  exact (V.finite_dyadic_iff_short ha hS hg).mpr fun g _ => hv g

end
end ZilberPink.Coordinates.Variation
