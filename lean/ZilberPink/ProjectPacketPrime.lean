import ZilberPink.ProjectPacketWitness

/-!
# A generic test point for all relations of a holomorphic sheet
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter
open scoped Topology

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

private def ideal (E : CoeffField) (V : ℂ → Set (Vec n)) : Ideal (MvPolynomial (Fin (n+1)) E) where
  carrier := {p | Vanishes V p}
  add_mem' hp hq z v hv := by rw [MvPolynomial.eval₂_add,hp z v hv,hq z v hv,add_zero]
  zero_mem' z v _ := by simp
  smul_mem' a p hp z v hv := by rw [smul_eq_mul,MvPolynomial.eval₂_mul,hp z v hv,mul_zero]

theorem PrimeOver.witness [NumberField E] (h : PrimeOver E V) (hi : {z | (V z).Nonempty}.Infinite)
    (hP : Nonempty (Presentation E V)) : Witness E V := by
  haveI : Countable E := ((Algebraic.countable ℚ ℂ).mono
    (show (E : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from fun x hx =>
      IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic (⟨x,hx⟩:E)))).to_subtype
  have hp : (ideal E V).IsPrime := by
    refine ⟨fun he => ?_,fun h' => h.2 _ _ h'⟩
    obtain ⟨z,v,hv⟩ := h.1
    have h₁ : 1 ∈ ideal E V := by rw [he]; trivial
    have hh := h₁ z v hv
    simp at hh
  obtain ⟨x,hx⟩ := Specialization.exists_point_of_prime E (ideal E V) hp
  let z := x 0
  let v := Fin.tail x
  have hg (p : MvPolynomial (Fin (n+1)) E) : value p z v = 0 ↔ Vanishes V p := by
    change MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons (x 0) (Fin.tail x)) p = 0 ↔ p ∈ ideal E V
    simpa using hx p
  have ht := transcendental_of_generic (fun p => (hg p).mp) hi
  refine ⟨z,v,fun h => ht (h.symm ▸ isAlgebraic_zero),hg,fun i => ?_⟩
  obtain ⟨P⟩ := hP
  obtain ⟨q,hq⟩ := equation_coordinate i (P.F i)
  have hh : (atValue (P.F i) z).eval (v i) = 0 := by
    rw [← hq]
    apply (hg q).mpr
    exact fun t w hw => (hq _ _).trans (P.roots t w hw i)
  have hn : atValue (P.F i) z ≠ 0 := by
    intro he
    have he' : (atValue (P.F i) z).coeff (P.F i).natDegree = 0 := by rw [he,coeff_zero]
    apply ht
    refine ⟨(P.F i).leadingCoeff,leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (P.pos i)),?_⟩
    simpa [atValue,coeff_map,aeval_def] using he'
  refine (finite_setOf_isRoot hn).subset ?_
  rintro _ ⟨σ,hσ,hz,rfl⟩
  exact hz ▸ CycloSpecialization.aut_value σ hσ hh

theorem prime_branch {U : Set ℂ} {v : ℂ → Vec n} (ho : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
    (ha : AnalyticOnNhd ℂ v U) : PrimeOver E (branch U v) := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨⟨x,v x,hx,rfl⟩,fun p q h => ?_⟩
  have han (f : MvPolynomial (Fin (n+1)) E) : AnalyticOnNhd ℂ (fun t => value f t (v t)) U := by
    intro z hz
    induction f using MvPolynomial.induction_on with
    | C c => simpa [value] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (c:ℂ)) z)
    | add f g hf hg => simpa only [value,MvPolynomial.eval₂_add] using hf.add hg
    | mul_X f i hf =>
      simp only [value,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
      apply hf.mul
      cases i using Fin.cases with
      | zero => exact analyticAt_id
      | succ i => exact analyticAt_pi_iff.mp (ha z hz) i
  by_cases hp : ∀ t ∈ U, value p t (v t) = 0
  · exact Or.inl (fun t w hw => hw.2.symm ▸ hp t hw.1)
  push Not at hp
  obtain ⟨t,ht,hp⟩ := hp
  have he : (fun z => value q z (v z)) =ᶠ[𝓝 t] 0 := by
    filter_upwards [ho.mem_nhds ht,(han p t ht).continuousAt.eventually_ne hp] with z hz hp
    have hh := h z (v z) ⟨hz,rfl⟩
    rw [MvPolynomial.eval₂_mul,mul_eq_zero] at hh
    exact hh.resolve_left hp
  have hq := (han q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht he
  exact Or.inr (fun t w hw => hw.2.symm ▸ hq hw.1)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
