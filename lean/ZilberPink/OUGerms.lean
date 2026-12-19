import ZilberPink.OUConnection
import ZilberPink.OUParameter
import ZilberPink.OGFamily

/-!
# Germ comparison using rational horizontal equations

Each pair of parameter lines can use its own finite list
of coordinates and equations. The single simultaneous
map still requires the alternating scalar tests on the
diagram of all the directional jets.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

variable {r k : ℕ}

def RationalHorizontalPair (σ : ArithmeticAut) (F G : Frame r k) : Prop :=
  ∃ (I : Type) (_ : Finite I) (x y : ℂ → I → ℂ)
    (T U C D : Frame r r) (A B : Frame r k),
    ConjugateODE σ.toRingEquiv x y ∧ Transport T C ∧ Transport U D ∧
    RationalEntries σ x y C D ∧ RationalEntries σ x y A B ∧
    F =ᶠ[𝓝 0] (fun z => T z * A z) ∧ G =ᶠ[𝓝 0] (fun z => U z * B z)

theorem RationalHorizontalPair.derivatives {σ : ArithmeticAut} {F G : Frame r k}
    (h : RationalHorizontalPair σ F G) : ConjugateDerivatives σ F G := by
  obtain ⟨I, _, x, y, T, U, C, D, A, B, H, ht, hu, hc, hf, he, he'⟩ := h
  intro n i j
  have h₁ : (fun z => F z i j) =ᶠ[𝓝 0] fun z => (T z * A z) i j :=
    he.mono fun _ e => congrFun (congrFun e i) j
  have h₂ : (fun z => G z i j) =ᶠ[𝓝 0] fun z => (U z * B z) i j :=
    he'.mono fun _ e => congrFun (congrFun e i) j
  rw [h₁.iteratedDeriv_eq n, h₂.iteratedDeriv_eq n]
  exact H.horizontal ht hu hc hf n i j

variable {d : ℕ} {I J : Type} {h : I → ℕ} {ν : J → Type} [∀ j, Fintype (ν j)]

theorem exists_germ_map_of_rational (W : ∀ j, Submodule ℂ ((ν j × Fin r) → ℂ))
    (B : ∀ i, LocalFrame d r (h i)) (hr : PluckerRatios (familySpaces W B))
    (hb : ∀ i, RegularFrame (B i)) (σ : ArithmeticAut) (C : ∀ i, LocalFrame d r (h i))
    (hc : ∀ i, RegularFrame (C i))
    (he : ∀ i (v : Directions d), RationalHorizontalPair σ
      (fun z => B i (z • v.val)) (fun z => C i (z • v.val))) :
    ∃ A : Matrix (Fin r) (Fin r) ℂ, A.det ≠ 0 ∧ MovesSpaces W σ A ∧
      ∀ i, ∀ᶠ x in 𝓝 0, (B i x).mulVecLin.range.map A.mulVecLin = (C i x).mulVecLin.range :=
  exists_germ_map W B hr hb σ C hc fun i v => (he i v).derivatives

end ZilberPink.OrbitDescent.Jet
