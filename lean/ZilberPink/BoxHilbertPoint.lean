import ZilberPink.BoxHilbertTests
import ZilberPink.BoxHilbertScalar
import ZilberPink.BoxHilbertStep

/-!
# Simultaneous Hilbert points with uniformly small conjugates

The number field may depend on the tests. There is no degree bound
on the point. Each component is integral and every complex embedding
has modulus at most two.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open CycloSpecialization
variable {E : CoeffField} [NumberField E]

theorem solve_scalar (s : Tests (Polynomial E)) :
    ∃ (F : CoeffField) (_ : NumberField F) (φ : Polynomial E →+* F),
      (∀ x, (φ (C x):ℂ) = (x:E)) ∧ Small (φ X) ∧ Solves s φ := by
  classical
  let U := s.2.filter (fun p => p.Monic ∧ Irreducible p)
  have hu (p) (hp : p ∈ U) : Cover p := by
    obtain ⟨-,hm,hi⟩ := Finset.mem_filter.mp hp
    exact ⟨hm,Nat.pos_of_ne_zero (fun h => hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hm h]; exact isUnit_one)),hi⟩
  let W := s.1.biUnion fun p => (p.map (algebraMap E ℂ)).roots.toFinset
  obtain ⟨x,hx,hs,hi⟩ := small_scalar U hu W
  let F := join E x
  have : FiniteDimensional ℚ (field x) := IntermediateField.adjoin.finiteDimensional hs.integral.tower_top
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup E (field x)
  have : NumberField F := NumberField.of_module_finite ℚ F
  let e := (IntermediateField.inclusion (show E ≤ F from le_sup_left)).toRingHom
  let φ := eval₂RingHom e (parameter E x)
  have he (p : Polynomial E) : (φ p:ℂ) = (p.map (algebraMap E ℂ)).eval x := by
    change (algebraMap F ℂ) (p.eval₂ e _) = _
    rw [hom_eval₂,eval_map]
    rfl
  refine ⟨F,inferInstance,φ,fun y => ?_,?_,?_⟩
  · rw [he,map_C,eval_C]
    rfl
  · rwa [he,map_X,eval_X]
  constructor
  · intro p hp hn hv
    apply hx
    refine Finset.mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hn)).mpr ?_)⟩
    change (p.map (algebraMap E ℂ)).eval x = 0
    rw [← he,hv]
    rfl
  exact fun p hp hm hir => hi p (Finset.mem_filter.mpr ⟨hp,hm,hir⟩)

private theorem solve_bivariate {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {A : Type} [CommRing A] (s : Tests A) (e : A ≃+* Polynomial R)
    (K : Tests R → CoeffField) [∀ i, NumberField (K i)]
    (φ : (i : Tests R) → R →+* K i) (h : ∀ i, Solves i (φ i)) :
    ∃ (i : Tests R) (F : CoeffField) (_ : NumberField F) (ψ : Polynomial (K i) →+* F),
      (∀ x, (ψ (C x):ℂ) = (x:K i)) ∧ Small (ψ X) ∧ Solves s ((ψ.comp (mapRingHom (φ i))).comp e.toRingHom) := by
  classical
  let t := s.image e.toRingHom
  obtain ⟨i,hi⟩ := ((good_of_solves h).polynomial.solves t).exists
  let a := mapRingHom (φ i)
  obtain ⟨F,hF,ψ,hψ,hψ',hj⟩ := solve_scalar (t.image a)
  have hψ'' : Solves t (ψ.comp a) := Solves.comp (φ:=a) (ψ:=ψ) hi hj
  exact ⟨i,F,hF,ψ,hψ,hψ',(solves_equiv s e).comp hψ''⟩

abbrev Poly (E : CoeffField) (d : ℕ) := MvPolynomial (Fin d) E

theorem solve (d : ℕ) (s : Tests (Poly E d)) :
    ∃ (F : CoeffField) (_ : NumberField F) (φ : Poly E d →+* F),
      (∀ x, (φ (MvPolynomial.C x):ℂ) = (x:E)) ∧ (∀ j, Small (φ (MvPolynomial.X j))) ∧ Solves s φ := by
  classical
  induction d with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv E (Fin 0)
    exact ⟨E,inferInstance,e.toRingHom,fun x => congrArg (algebraMap E ℂ) (e.apply_symm_apply x),
      fun j => Fin.elim0 j,solves_equiv s e⟩
  | succ d ih =>
    choose K hK φ hc hs h using ih
    haveI : ∀ i, NumberField (K i) := hK
    let e := (MvPolynomial.finSuccEquiv E d).toRingEquiv
    obtain ⟨i,F,hF,ψ,hψ,hψ',ha⟩ := solve_bivariate s e K φ h
    let a := ψ.comp (mapRingHom (φ i))
    refine ⟨F,hF,a.comp e.toRingHom,fun x => ?_,?_,ha⟩
    · change (ψ (((MvPolynomial.finSuccEquiv E d) (MvPolynomial.C x)).map (φ i)):ℂ) = (x:E)
      rw [show (MvPolynomial.finSuccEquiv E d) (MvPolynomial.C x) = C (MvPolynomial.C x) from
        (MvPolynomial.finSuccEquiv E d).commutes x,map_C,hψ,hc]
    intro j
    change Small (ψ (((MvPolynomial.finSuccEquiv E d) (MvPolynomial.X j)).map (φ i)))
    refine Fin.cases ?_ (fun j => ?_) j
    · rwa [MvPolynomial.finSuccEquiv_X_zero,map_X]
    rw [MvPolynomial.finSuccEquiv_X_succ,map_C,hψ]
    exact hs i j

end
end ZilberPink.BoxHilbert
