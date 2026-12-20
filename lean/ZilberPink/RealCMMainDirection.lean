import ZilberPink.RealCMUnboundedSamples
import ZilberPink.RealCMResidueDirection

/-!
# An obstruction at infinity to infinitely many simultaneous CM points
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Precision CuspBalance MvPolynomial
variable {k : ℕ} {A : Set (Vec k)} {E : Set (Poly k)}

/-- Algebraic ratios involving the principal slot force equal
values in the original tuple. The exceptional direction need not
be a classical limit of scalar multiples of the original tuples. -/
theorem oblique_direction (h : (simultaneous A).Infinite) (ha : A ⊆ zeros E) :
    ∃ (σ : ℂ ≃+* ℂ) (j : Fin k) (v : Vec k), (∀ i, (v i).im = 0) ∧ v j ≠ 0 ∧
      (∀ p ∈ E, eval v ((leading p).map σ.toRingHom) = 0) ∧
      ∃ w ∈ A, ∀ i (a : ℂ), IsAlgebraic ℚ a → v j = a * v i → a = 1 ∧ w j = w i := by
  obtain ⟨σ,j,hs⟩ := marked_unbounded h ha
  choose m hm x hx using hs
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : Tendsto m (L : Filter ℕ) atTop :=
    (tendsto_atTop_mono hm tendsto_id).mono_left (Ultrafilter.of_le _)
  have hr (i : Fin k) : InRange m (fun n => x n i) := fun n => (hx n).1 i
  have hp : Principal m (fun n => x n j) := fun n => (hx n).2.1
  obtain ⟨v,hv,hj,he,hq⟩ := real_ratios hl hr hp
  refine ⟨σ,j,v,hv,hj,?_,?_⟩
  · intro p hP
    rw [←leading_map]
    apply he
    apply reduce_leading (reduce_factor hl)
    exact .of_forall fun n => ⟨jInvariant ∘ x n,eval_conjugate (hx n).2.2.2 hP,rfl⟩
  have ho : ∀ᶠ n in (L : Filter ℕ), ∀ i, v j = v i → jInvariant (x n j) = jInvariant (x n i) := by
    apply eventually_all.mpr
    intro i
    by_cases h : v j = v i
    · exact (hq i 1 isAlgebraic_one (by rwa [one_mul])).2.mono fun n hn _ => hn
    exact .of_forall fun _ hi => (h hi).elim
  obtain ⟨n,hn⟩ := ho.exists
  obtain ⟨w,hw,τ,ht⟩ := (hx n).2.2.1
  refine ⟨w,hw,fun i a ha he => ?_⟩
  have ha' := (hq i a ha he).1
  rw [ha',one_mul] at he
  exact ⟨ha',τ.injective ((congrFun ht j).trans ((hn i he).trans (congrFun ht i).symm))⟩
end
end ZilberPink.Legendre.RealCM
