import ZilberPink.ConjugateClosureEnds
import ZilberPink.ArithmeticRetractMoving
import ZilberPink.TwistVariation

/-!
# Arithmetic flat connections for tensor representations
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates AffineLine
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s} {A : ℂ → Mat r}

def Realization.tensorAction (C : Realization V A) (D : TensorAction r s)
    (hi : ∀ i, W.patch i ⊆ V.patch i)
    (he : ∀ x y (h : y ∈ W.patch x), (W.transition (W.covers y) h).l = D.F (V.transition (V.covers y) (hi _ h)).l) :
    Realization W (D.dF ∘ A) where
  C x := D.F ∘ C.C x
  det x := D.det_ne (C.det x)
  equation x := D.linear (C.equation x)
  overlap x := (C.overlap x).mono fun y hy h => by
    change D.F (C.C _ _) * _ = D.F _
    rw [he,← D.mul,hy (hi _ h)]

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (h : ArithmeticConnection V)
include hp h

theorem ArithmeticConnection.tensorAction (D : TensorAction r s) (hi : ∀ i, W.patch i ⊆ V.patch i)
    (he : ∀ x y (h : y ∈ W.patch x), (W.transition (W.covers y) h).l = D.F (V.transition (V.covers y) (hi _ h)).l) :
    ArithmeticConnection W := by
  obtain ⟨A,ha,hb,⟨C⟩⟩ := h
  let R := C.tensorAction D hi he
  have hg := D.ends hb
  refine ⟨_,(R.regular_of_logarithmicEnds hg).arithmetic hp ?_,hg,⟨R⟩⟩
  intro σ t ht
  simp only [Function.comp_apply,ha.equivariant hp σ t ht,D.dmap]

theorem ArithmeticConnection.tensorVariation (m k : ℕ) : ArithmeticConnection (V.tensorVariation m k) := by
  refine h.tensorAction hp (TensorAction.rep r m k V.weight) (fun _ => Set.Subset.rfl) fun x y hy => ?_
  exact Twist.map_liftRep m k V.weight (Int.castRingHom ℂ) (V.change y x y)

theorem ArithmeticConnection.endomorphisms : ArithmeticConnection V.endomorphisms := by
  obtain ⟨A,ha,hb,⟨C⟩⟩ := h
  have he := Retract.ends_ad hb
  exact ⟨_,(C.endomorphisms.regular_of_logarithmicEnds he).arithmetic hp (Retract.equivariant_ad (ha.equivariant hp)),
    he,⟨C.endomorphisms⟩⟩

end
end ZilberPink.Fuchsian
