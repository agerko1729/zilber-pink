import ZilberPink.JointDominanceSimple
import ZilberPink.MRSpan

/-!
# Simplicity of the rational monodromy Lie algebra

Use the matrix commutator and test ideals defined over the rationals.
The condition also allows the zero algebra. It is independent of the
chosen marking on a connected smooth model.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {r : ℕ}

/-- There is no nonzero proper rational Lie ideal in the given space of matrices. -/
def NoProperRationalIdeal (L : Submodule ℂ (Mat r)) : Prop :=
  ∀ J : Submodule ℂ (Mat r), RationalSpace J → J ≤ L →
    (∀ A ∈ L, ∀ T ∈ J, A * T - T * A ∈ J) → J = ⊥ ∨ J = L

theorem NoProperRationalIdeal.conjugate {L M : Submodule ℂ (Mat r)} (h : NoProperRationalIdeal L)
    (e : RationalChange r) (hf : MapsTo e.act L M) (hg : MapsTo e.reverse.act M L) :
    NoProperRationalIdeal M := by
  intro J hJ hj ht
  let K := J.comap (sandwich e.l e.v)
  have hk : RationalSpace K := by
    intro σ A hA
    have he := hJ σ (e.act A) hA
    change e.l * A.map σ * e.v ∈ J
    simpa only [RationalChange.act,Matrix.map_mul,e.map_l_aut,
      show e.v.map σ = e.v from e.reverse.map_l_aut σ] using he
  have hkl : K ≤ L := by
    intro A hA
    have he : e.reverse.act (e.act A) ∈ L := hg (hj hA)
    rwa [e.reverse_act] at he
  have hb : ∀ A ∈ L, ∀ T ∈ K, A * T - T * A ∈ K := by
    intro A hA T hT
    change sandwich e.l e.v (A * T - T * A) ∈ J
    rw [map_sub]
    change e.act (A * T) - e.act (T * A) ∈ J
    rw [e.act_mul,e.act_mul]
    exact ht _ (hf hA) _ hT
  rcases h K hk hkl hb with he | he
  · left
    refine bot_unique fun A hA => ?_
    have ha : e.reverse.act A ∈ K := by
      change e.act (e.reverse.act A) ∈ J
      rwa [e.act_reverse]
    have hz : e.reverse.act A = 0 := he.le ha
    change A = 0
    rw [← e.act_reverse A,hz]
    exact map_zero (sandwich e.l e.v)
  right
  refine le_antisymm hj fun A hA => ?_
  have ha : e.act (e.reverse.act A) ∈ J := he.ge (hg hA)
  rwa [e.act_reverse] at ha

namespace Variation

variable {B : ModelObj} (V : Variation B.M r)

theorem noProperRationalIdeal_at {z : B.X}
    (h : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z))) (x : B.X) :
    NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)) := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point z) (B.M.point x)
  have hg := V.transport_maps_algebraicMonodromy γ.symm
  rw [V.transportChange_symm] at hg
  exact h.conjugate (V.transportChange γ)
    ((V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ))
    ((V.transportChange γ).reverse.maps_lie hg)

theorem noProperRationalIdeal_of_simple (z : B.X) [LieAlgebra.IsSimple ℂ (V.monodromyLie z)] :
    NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)) := by
  intro J _ hj ht
  let I : LieIdeal ℂ (V.monodromyLie z) :=
    { toSubmodule := J.comap (V.monodromyLie z).toSubmodule.subtype
      lie_mem := fun {A T} hT => ht A.val A.property T.val hT }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with he | he
  · left
    refine bot_unique fun A hA => ?_
    let X : V.monodromyLie z := ⟨A,hj hA⟩
    have hx : X ∈ I := hA
    rw [he] at hx
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hx)
  right
  refine le_antisymm hj fun A hA => ?_
  change (⟨A,hA⟩ : V.monodromyLie z) ∈ I
  rw [he]
  trivial

end Variation
end
end ZilberPink.Coordinates
