import ZilberPink.AABFiber
import ZilberPink.ZVPaths

/-!
# A punctured line supplying all loop classes

After changing coordinates, we can take one vertical
line over a generic value and then change base point.
-/

namespace ZilberPink.PathCover

open Coordinates Set Function PolynomialOpen Path.Homotopic.Quotient

noncomputable section

variable {n : ℕ}

theorem surjective_of_polynomial (p : MvPolynomial (Fin (n+1)) ℂ)
    (w : {x : Vec (n+1) // MvPolynomial.eval x p ≠ 0}) :
    ∃ (P : Finset ℂ) (x : punctured P)
      (φ : FundamentalGroup (punctured P) x →* FundamentalGroup _ w), Surjective φ := by
  have hp : p ≠ 0 := fun h => w.property (by simp [h])
  obtain ⟨e,f,hm,he⟩ := monic_coordinates hp
  let D := {x : Vec (n+1) | MvPolynomial.eval x p ≠ 0}
  have hd : IsOpen D := isOpen_ne_fun p.continuous_eval continuous_const
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp (pathConnected_polynomial w.property)
  let E : region f ≃ₜ D := e.subtype (fun t => (he t).symm)
  obtain ⟨a,ha⟩ := (show ∀ᶠ x in ComplexGerms.generic (0 : Vec n), x ∈ good f from generic_good hm 0).exists
  let b := fiberPoint hm a
  let z := atFiber hm a b
  let ψ := loopEquiv (hasBasis_of_isOpen (open_region f)) (hasBasis_of_isOpen hd) E z
  let c : Path (E z) w := PathConnectedSpace.somePath (E z) w
  let A := ψ.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath c)
  exact ⟨roots f a,b,A.toMonoidHom.comp (FundamentalGroup.map (atFiber hm a) b),
    A.surjective.comp (fiber_surjective hm ha)⟩

theorem finite_alphabet_of_surjective {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (hf : Surjective f) (hg : ∃ S : Set G, S.Finite ∧ Submonoid.closure S = ⊤) :
    ∃ S : Set H, S.Finite ∧ Submonoid.closure S = ⊤ := by
  obtain ⟨S,hS,h⟩ := hg
  refine ⟨f '' S,hS.image _,top_unique ?_⟩
  have hs : Submonoid.closure S ≤ (Submonoid.closure (f '' S)).comap f :=
    Submonoid.closure_le.mpr fun _ hy => Submonoid.subset_closure (mem_image_of_mem f hy)
  rw [h] at hs
  intro a _
  obtain ⟨b,rfl⟩ := hf a
  exact hs (Submonoid.mem_top b)

theorem finite_alphabet_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (x : X) :
    ∃ S : Set (FundamentalGroup X x), S.Finite ∧ Submonoid.closure S = ⊤ := by
  have : Subsingleton (FundamentalGroup X x) := ⟨by
    intro a b
    change a.toPath = b.toPath
    obtain ⟨u,hu⟩ := mk_surjective a.toPath
    obtain ⟨v,hv⟩ := mk_surjective b.toPath
    have he : u = v := by ext t; exact Subsingleton.elim _ _
    rw [← hu,← hv,he]⟩
  exact ⟨univ,finite_univ,Submonoid.closure_univ⟩

end
end ZilberPink.PathCover
