import ZilberPink.FinePrime
import ZilberPink.TupleSpecialization
import ZilberPink.NumberFieldPolynomial

/-!
# Lifting algebraic points of the fine polydisk

The inverse property isolates the lift inside the
common zero set with fixed projected coordinates.
This proves algebraicity without an estimate for
the number or height of its conjugates.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

def AlgebraicRows (a : ℕ) : Prop := ∀ i ∈ N.s, ∀ j, IsAlgebraic ℚ ((N.p a i).coeff j)

theorem eventually_algebraicRows : ∀ᶠ a in (L : Filter ℕ), N.AlgebraicRows a := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(N.system.low i).eventually_tests] with a ha _ j
  obtain ⟨K,tK,fK,σ,p,_,_,_,he⟩ := ha
  letI := tK
  letI := fK
  rw [he]
  exact Chow.algebraic_numberField_map σ p j

end MaximalSystem

namespace MaximalSystem.FineSheet

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} (F : N.FineSheet a j R)

theorem algebraic (hA : N.AlgebraicRows a) {t : Vec (dimension N.s)} (ht : t ∈ ball (x a ∘ j) R)
    (ha : ∀ i, IsAlgebraic ℚ (t i)) : ∀ i, IsAlgebraic ℚ (F.lift t i) := by
  obtain ⟨y,hy,hya,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense (F.lift t)) _
    (isOpen_ball.mem_nhds (F.lift_mem ht))
  have he (i) (hi : i ∈ N.s) : eval y (N.p a i) = 0 := by
    obtain ⟨q,hq⟩ := Chow.exists_algebraic_lift (hA i hi)
    have h := F.equations _ ht i hi
    rw [← hq,eval_map] at h ⊢
    exact hs q h
  have hp : y ∘ j = t := by
    funext i
    let c : algebraicClosure ℚ ℂ := ⟨t i, mem_algebraicClosure_iff.mpr (ha i)⟩
    have h := hs (X (j i) - C c)
    simp only [eval₂_sub,eval₂_X,eval₂_C,sub_eq_zero] at h
    exact h (congrFun (F.projects _ ht) i)
  rw [← hp,F.recovers _ hy he]
  exact hya

theorem exists_algebraic_of_open (hA : N.AlgebraicRows a) {U : Set (Vec (dimension N.s))}
    (ho : IsOpen U) (hu : U ⊆ ball (x a ∘ j) R) (hne : U.Nonempty) :
    ∃ t ∈ U, ∀ i, IsAlgebraic ℚ (F.lift t i) := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨v,hv,hva,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense t) _ (ho.mem_nhds ht)
  exact ⟨v,hv,F.algebraic hA (hu hv) hva⟩

theorem exists_algebraic_avoiding (hA : N.AlgebraicRows a) {q : JetRing n} (hq : q ∉ (N.prime a).asIdeal) :
    ∃ t ∈ ball (x a ∘ j) R, eval (F.lift t) q ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (F.lift t i) := by
  rw [F.prime_iff] at hq
  push Not at hq
  obtain ⟨t,ht,hq⟩ := hq
  have he := ((q.continuous_eval.continuousAt.comp (F.analytic _ ht).continuousAt).eventually_ne hq)
  obtain ⟨v,⟨hv,hq⟩,hva,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense t) _
    ((show ∀ᶠ v in 𝓝 t, v ∈ ball (x a ∘ j) R from isOpen_ball.mem_nhds ht).and he)
  exact ⟨v,hv,hq,F.algebraic hA hv hva⟩

end MaximalSystem.FineSheet
end
end ZilberPink.Precision.Locus
