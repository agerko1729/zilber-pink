import ZilberPink.ComparisonOrbitProjection
import ZilberPink.ComparisonOrbitCoefficients
import ZilberPink.ADCRational

/-!
# Uniform equations for the conjugates of a complex graph value

A finite tuple of scalar functions with Zariski closed complex
graphs is piecewise rational. At an arithmetic point its arithmetic
orbit therefore has equations of bounded degree, even when the
values are transcendental.
-/

namespace ZilberPink.ArithmeticOrbit

open Coordinates MvPolynomial Set TopologicalSpace
noncomputable section

variable {n m : ℕ}

/-- Degree needed to cut out the Zariski closure of the orbit. -/
def DegreeBound (v : Vec m) (N : ℕ) : Prop :=
  ∀ (p : MvPolynomial (Fin m) ℂ) (y : Vec m), Vanishes v p → eval y p ≠ 0 →
    ∃ q : MvPolynomial (Fin m) ℂ, q.totalDegree ≤ N ∧ Vanishes v q ∧ eval y q ≠ 0

theorem DegreeBound.mono {v : Vec m} {a b : ℕ} (h : DegreeBound v a) (he : a ≤ b) : DegreeBound v b := by
  intro p y hp hy
  obtain ⟨q,hq,hv,hh⟩ := h p y hp hy
  exact ⟨q,hq.trans he,hv,hh⟩

theorem degree_of_ratios (A B : Fin m → MvPolynomial (Fin n) ℂ) :
    ∃ N : ℕ, ∀ x : Vec n, (∀ i, IsAlgebraic ℚ (x i)) → (∀ i, eval x (B i) ≠ 0) →
      DegreeBound (fun i => eval x (A i) / eval x (B i)) N := by
  obtain ⟨d,t,ht⟩ := coefficient_tuple (Sum.elim A B)
  obtain ⟨N,hN⟩ := uniform_ratio_separator t m 1
  refine ⟨N,fun x hx hb => ?_⟩
  obtain ⟨f,hf,he⟩ := ht x hx
  apply hN _ (fun i => f (.inl i)) (fun i => f (.inr i)) (fun i => ⟨hf _,hf _⟩)
  intro σ i
  rw [he,he]
  exact ⟨(map_ne_zero σ).mpr (hb i),map_div₀ σ _ _⟩

variable {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n} {F : X → Vec m}

theorem point_algebraic (hM : M.StableOverAlgebraics) {x : X}
    (hx : Chow.DefinedOverAlgebraics M.chow {x}) : M.AlgebraicPoint x := by
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  apply M.algebraicPoint_of_chart hj
  intro i
  apply algebraic_of_finite_orbit
  apply (finite_singleton (M.chart j x i)).subset
  rintro _ ⟨σ,rfl⟩
  have he : hM.act σ x = x := by simpa using hM.image_eq_of_definedOverAlgebraics hx σ
  have ht := (hM.chart_act σ hj).2
  rw [he] at ht
  exact congrFun ht.symm i

theorem degree_at_algebraic (hF : ∀ i, IsClosed (M.scalarGraph (fun x => F x i))) :
    ∃ N : ℕ, ∀ x : X, M.AlgebraicPoint x → DegreeBound (F x) N := by
  classical
  letI := M.noetherian
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  suffices ∀ Z : Closeds X, ∃ N, ∀ x ∈ (Z : Set X), M.AlgebraicPoint x → DegreeBound (F x) N by
    obtain ⟨N,hN⟩ := this ⟨univ,isClosed_univ⟩
    exact ⟨N,fun x => hN x (mem_univ _)⟩
  intro Z
  induction Z using wf.induction with
  | h Z ih =>
    by_cases hir : IsIrreducible (Z : Set X)
    swap
    · obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
      letI := hs.to_subtype
      have hlt (B : S) : B.val ⊂ (Z : Set X) :=
        lt_of_le_of_ne (he.symm ▸ subset_sUnion_of_mem B.property) fun e => hir (e ▸ hi _ B.property)
      choose k hk using fun B : S => ih ⟨B.val,hc _ B.property⟩ (hlt B)
      obtain ⟨N,hN⟩ := Finite.exists_le k
      refine ⟨N,fun x hx ha => ?_⟩
      obtain ⟨B,hB,hx⟩ := mem_sUnion.mp (he ▸ hx)
      exact (hk ⟨B,hB⟩ x hx ha).mono (hN _)
    let Y : Subvariety X := ⟨Z,hir,Z.isClosed⟩
    obtain ⟨y,hy⟩ := hir.nonempty
    have hj : ∃ j, M.rep y j ≠ 0 := by
      by_contra! h
      exact M.nonzero y (funext h)
    obtain ⟨j,hj⟩ := hj
    have ht (i) := ProjectiveModel.scalarEquations_of_isClosed (hF i)
    obtain ⟨U,A,B,ho,⟨z,hz,hz'⟩,he⟩ := ProjectiveModel.ScalarEquations.simultaneous ht (Y:=Y) ⟨y,hy,hj⟩
    have hd : (Z : Set X) \ U ⊂ Z := lt_of_le_of_ne (fun _ h => h.1) fun e =>
      (show z ∈ (Z : Set X) \ U from e.symm ▸ (show z ∈ (Z : Set X) from hz)).2 hz'
    obtain ⟨a,ha⟩ := ih ⟨(Z : Set X) \ U,Z.isClosed.sdiff ho⟩ hd
    obtain ⟨b,hb⟩ := degree_of_ratios A B
    refine ⟨max a b,fun x hx hh => ?_⟩
    by_cases hu : x ∈ U
    swap
    · exact (ha x ⟨hx,hu⟩ hh).mono (le_max_left ..)
    obtain ⟨hjx,hv⟩ := he x ⟨hx,hu⟩
    have hq (i) : IsAlgebraic ℚ (M.chart j x i) := by
      obtain ⟨c, hc, h⟩ := hh
      have ht := (h i).mul (h j).inv
      rwa [← div_eq_mul_inv, mul_div_mul_left _ _ hc] at ht
    have h₀ : F x = fun i => eval (M.chart j x) (A i) / eval (M.chart j x) (B i) := funext fun i => (hv i).2
    rw [h₀]
    exact (hb _ hq (fun i => (hv i).1)).mono (le_max_right ..)

theorem degree_of_closed_graphs (hM : M.StableOverAlgebraics) (hF : ∀ i, IsClosed (M.scalarGraph (fun x => F x i))) :
    ∃ N : ℕ, ∀ x : X, Chow.DefinedOverAlgebraics M.chow {x} → DegreeBound (F x) N := by
  obtain ⟨N,hN⟩ := degree_at_algebraic hF
  exact ⟨N,fun x hx => hN x (point_algebraic hM hx)⟩

end
end ZilberPink.ArithmeticOrbit
