import ZilberPink.RTTransport

/-!
# Flat comparison for a circle of monodromy representations

The determinant hypothesis on loops suffices to extend
the given intertwiners. Preservation of the determinant
in every fiber uses the common determinant transport
along all paths.
-/

namespace ZilberPink.Arithmetic.ComplexTransport

variable {X V : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (P : ComplexTransport X V) (Q : Circle → ComplexTransport X V) (z : X)
    (N : Subgroup (FundamentalGroup X z)) [N.Normal]
    [Representation.IsIrreducible ((P.monodromy z).comp N.subtype)]
    (B : Circle → V ≃ₗ[ℂ] V)

theorem existsUnique_flat_of_circle_twist
    (hN : ∀ a u, u ∈ N → ∀ v, B a (P.monodromy z u v) = (Q a).monodromy z u (B a v))
    (hd : ∀ a g, ((Q a).monodromy z g).det = (P.monodromy z g).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio (P.monodromy z) ((Q a).monodromy z) (B a) g v))
    (hQ : Q 1 = P) (hB : B 1 = LinearEquiv.refl ℂ V) (a : Circle) :
    ∃! F : X → V ≃ₗ[ℂ] V, F z = B a ∧ P.Flat (Q a) F := by
  apply P.existsUnique_flat
  exact intertwines_of_circle_twist (P.monodromy z) N (fun t => (Q t).monodromy z) B
    hN hd hc (congrArg (fun R => R.monodromy z) hQ) hB a

theorem existsUnique_real_flat_of_circle_twist (j : X → V → V)
    (hN : ∀ a u, u ∈ N → ∀ v, B a (P.monodromy z u v) = (Q a).monodromy z u (B a v))
    (hd : ∀ a {x y} (p : Path.Homotopic.Quotient x y), ((Q a).along p).det = (P.along p).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio (P.monodromy z) ((Q a).monodromy z) (B a) g v))
    (hQ : Q 1 = P) (hB : B 1 = LinearEquiv.refl ℂ V)
    (hreal : ∀ a {x y} (p : Path.Homotopic.Quotient x y) v, (Q a).along p (j x v) = j y ((Q a).along p v))
    (hb : ∀ a v, B a (j z v) = j z (B a v)) (hb' : ∀ a, (B a).det = 1) (a : Circle) :
    ∃! F : X → V ≃ₗ[ℂ] V, F z = B a ∧ P.Flat (Q a) F ∧ (∀ x, (F x).det = 1) ∧
      ∀ x v, F x (j x v) = j x (F x v) := by
  have ht (a : Circle) (g : FundamentalGroup X z) : ((Q a).monodromy z g).det = (P.monodromy z g).det := by
    have he := congrArg Units.val (hd a g.toPath)
    rw [LinearEquiv.coe_det, LinearEquiv.coe_det] at he
    exact he
  obtain ⟨F, ⟨he, hf⟩, hu⟩ := P.existsUnique_flat_of_circle_twist Q z N B hN ht hc hQ hB a
  refine ⟨F, ⟨he, hf, ?_, ?_⟩, fun G h => hu G ⟨h.1, h.2.1⟩⟩
  · intro x
    rw [hf.det_eq z (fun p => (hd a p).symm) x, he, hb']
  · have hp := @hreal 1
    rw [hQ] at hp
    exact hf.commutes z j hp (@hreal a) (by rw [he]; exact hb a)

end ZilberPink.Arithmetic.ComplexTransport
