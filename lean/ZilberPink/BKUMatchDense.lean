import ZilberPink.OCMaximal
import ZilberPink.GenericProjection

/-!
# A transverse arc through a member of a family with dominant projection
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I : Type} [Fintype I] {S : Set (I → ℂ)} (u : Fin 2 → I)

def Thin (S : Set (I → ℂ)) : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 ∧ ∀ x ∈ S, eval (x ∘ u) p = 0

omit [Fintype I] in
theorem Thin.union {T : Set (I → ℂ)} (hs : Thin u S) (ht : Thin u T) : Thin u (S ∪ T) := by
  obtain ⟨p,hp,hs⟩ := hs
  obtain ⟨q,hq,ht⟩ := ht
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  rintro x (hx | hx)
  · rw [map_mul,hs x hx,zero_mul]
  rw [map_mul,ht x hx,mul_zero]

/-- As in `OrbitDescent.exists_prime_of_infinite`, maximize the
vanishing ideal while preserving the condition on the image. -/
theorem exists_prime (h : ¬ Thin u S) :
    ∃ T ⊆ S, ¬ Thin u T ∧ (vanishingIdeal ℂ T).IsPrime := by
  let U := {J : Ideal (MvPolynomial I ℂ) | ∃ T ⊆ S, ¬ Thin u T ∧ vanishingIdeal ℂ T = J}
  haveI : WellFoundedGT (Ideal (MvPolynomial I ℂ)) := IsNoetherian.wellFoundedGT inferInstance
  obtain ⟨_,⟨T,ht,hi,rfl⟩,hm⟩ := wellFounded_gt.has_min U ⟨_,S,Subset.rfl,h,rfl⟩
  let E := fun p : MvPolynomial I ℂ => {x ∈ T | eval x p = 0}
  have hev (p : MvPolynomial I ℂ) (hp : ¬ Thin u (E p)) : p ∈ vanishingIdeal ℂ T := by
    have hle : vanishingIdeal ℂ T ≤ vanishingIdeal ℂ (E p) := fun _ hq x hx => hq x hx.1
    have he := hle.eq_or_lt.resolve_right (hm _ ⟨E p,fun _ hx => ht hx.1,hp,rfl⟩)
    rw [he]
    exact fun _ hx => hx.2
  refine ⟨T,ht,hi,?_,?_⟩
  · intro he
    have hu : 1 ∈ vanishingIdeal ℂ T := by rw [he]; trivial
    exact hi ⟨1,one_ne_zero,fun x hx => by simpa only [map_one] using hu x hx⟩
  intro p q hpq
  by_cases hp : Thin u (E p)
  · refine Or.inr (hev q (fun hq => ?_))
    obtain ⟨b,hb,h'⟩ := Thin.union u hp hq
    refine hi ⟨b,hb,fun x hx => h' x ?_⟩
    have hz := hpq x hx
    rw [map_mul,mul_eq_zero] at hz
    exact hz.imp (fun he => ⟨hx,he⟩) (fun he => ⟨hx,he⟩)
  exact Or.inl (hev p hp)

theorem arc (hu : Injective u) (h : ¬ Thin u S) :
    ∃ w ∈ S, ∃ g : ℂ → (I → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = w ∧
      ∀ᶠ t in 𝓝 0, g t ∈ zeroLocus ℂ (vanishingIdeal ℂ S) ∧
        g t (u 0) = w (u 0) + t ∧ g t (u 1) = w (u 1) := by
  obtain ⟨T,ht,hi,hp⟩ := exists_prime u h
  obtain ⟨w,hw,hl⟩ := Elimination.exists_arc_lift hp u hu
  let f (t : ℂ) : Fin 2 → ℂ := ![w (u 0) + t,w (u 1)]
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr (by
    intro i; fin_cases i
    · exact analyticAt_const.add analyticAt_id
    exact analyticAt_const)
  obtain ⟨g,hg,h₀,hh⟩ := hl f hf (by ext i; fin_cases i <;> simp [f]) (.of_forall fun t p hp => by
    have he : p = 0 := by
      by_contra hn
      exact hi ⟨p,hn,fun x hx => hp _ ⟨x,hx,rfl⟩⟩
    simp [he])
  exact ⟨w,ht hw,g,hg,h₀,hh.mono fun _ hv =>
    ⟨fun p hp => hv.1 p (fun x hx => hp x (ht hx)),congrFun hv.2 0,congrFun hv.2 1⟩⟩

end
end ZilberPink.CurveMatch
