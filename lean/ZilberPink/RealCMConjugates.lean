import ZilberPink.RealCMDirections
import ZilberPink.ComparisonCostEquations
import ZilberPink.CMGaloisMatch

/-!
# A single conjugate carries a real direction

For an arbitrary system of polynomial equations over the complex
numbers, an infinite sequence of simultaneous CM points forces a
real direction at infinity in one conjugate of the zero set. No
coefficient of the system has to be algebraic. First replace the
tests on algebraic points by finitely many tests over the algebraic
numbers. This is why a finite list of conjugates suffices.
-/

namespace ZilberPink.Legendre.RealCM

open Set Coordinates MvPolynomial
noncomputable section
variable {k : ℕ}

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℂ

def zeros (E : Set (Poly k)) : Set (Vec k) := {v | ∀ p ∈ E, eval v p = 0}

def move (σ : ℂ ≃+* ℂ) (A : Set (Vec k)) : Set (Vec k) :=
  (fun v => σ ∘ v) '' A

private theorem map_eval (σ : ℂ ≃+* ℂ) (v : Vec k) (p : Poly k) :
    eval (σ ∘ v) (p.map σ.toRingHom) = σ (eval v p) := by
  rw [eval_map]
  exact (eval₂_comp σ.toRingHom v p).symm

theorem finite_conjugates_at_algebraic (E : Set (Poly k)) :
    ∃ U : Set (ℂ ≃+* ℂ), U.Finite ∧
      conjugates {v ∈ zeros E | ∀ i, IsAlgebraic ℚ (v i)} ⊆ ⋃ τ ∈ U, move τ (zeros E) := by
  classical
  obtain ⟨F,hF,h⟩ := Precision.exists_tests_on_algebraic_tuples E
  let D := ⋃ p ∈ (F : Set (Poly k)), (fun j => p.coeff j) '' (p.support : Set _)
  have hd : D.Finite :=
    F.finite_toSet.biUnion fun p _ => p.support.finite_toSet.image _
  have he : ∀ x ∈ D, IsAlgebraic ℚ x := by
    intro x hx
    obtain ⟨p,hp,j,_,rfl⟩ := mem_iUnion₂.mp hx
    exact hF p hp j
  obtain ⟨U,hU,hm⟩ := finite_matching hd he
  refine ⟨U,hU,?_⟩
  rintro _ ⟨v,⟨hv,ha⟩,σ,rfl⟩
  obtain ⟨τ,ht,hs⟩ := hm σ
  let ρ := σ.trans τ.symm
  have ha' (i) : IsAlgebraic ℚ ((ρ ∘ v) i) :=
    ((ha i).isIntegral.map ρ.toRingHom.toRatAlgHom).isAlgebraic
  have hv' : ρ ∘ v ∈ zeros E := by
    apply (h _ ha').mpr
    intro p hp
    have hh : p.map ρ.toRingHom = p := by
      ext j
      rw [coeff_map]
      by_cases hj : j ∈ p.support
      · change τ.symm (σ (p.coeff j)) = _
        rw [hs (mem_iUnion₂.mpr ⟨p,hp,j,hj,rfl⟩),τ.symm_apply_apply]
      rw [notMem_support_iff.mp hj,map_zero]
    calc
      _ = eval (ρ ∘ v) (p.map ρ.toRingHom) := by rw [hh]
      _ = ρ (eval v p) := map_eval ρ v p
      _ = 0 := by rw [(h v ha).mp hv p hp,map_zero]
  exact mem_iUnion₂.mpr ⟨τ,ht,ρ ∘ v,hv',funext fun i => τ.apply_symm_apply _⟩

theorem HasRealDirection.of_finite_cover {I : Type*} {U : Set I} (hU : U.Finite)
    {A : Set (Vec k)} {B : I → Set (Vec k)} (hb : A ⊆ ⋃ i ∈ U, B i)
    (h : HasRealDirection A) : ∃ i ∈ U, HasRealDirection (B i) := by
  obtain ⟨v,hv,hi,h⟩ := h
  let S (B : Set (Vec k)) := {u : ℝ × Vec k | ∃ y ∈ B, 0 < u.1 ∧ u.2 = u.1 • y}
  have hs : S A ⊆ ⋃ i ∈ U, closure (S (B i)) := by
    rintro x ⟨y,hy,hp,he⟩
    obtain ⟨j,hj,hy'⟩ := mem_iUnion₂.mp (hb hy)
    exact mem_iUnion₂.mpr ⟨j,hj,subset_closure ⟨y,hy',hp,he⟩⟩
  obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (closure_minimal hs (hU.isClosed_biUnion fun _ _ => isClosed_closure) h)
  exact ⟨j,hj,v,hv,hi,hu⟩

theorem direction_of_infinite_zeros {E : Set (Poly k)} (h : (simultaneous (zeros E)).Infinite) :
    ∃ σ : ℂ ≃+* ℂ, HasRealDirection (move σ (zeros E)) := by
  let A := {v ∈ zeros E | ∀ i, IsAlgebraic ℚ (v i)}
  have ha : (simultaneous A).Infinite := h.mono fun _ hv => ⟨hv.1,hv.2,fun i => exceptional_j_algebraic (hv.1 i)⟩
  obtain ⟨U,hU,hm⟩ := finite_conjugates_at_algebraic E
  obtain ⟨σ,_,hh⟩ := (direction_of_infinite ha).of_finite_cover hU hm
  exact ⟨σ,hh⟩

theorem eval_conjugate {E : Set (Poly k)} {σ : ℂ ≃+* ℂ} {v : Vec k}
    (hv : v ∈ move σ (zeros E)) {p : Poly k} (hp : p ∈ E) :
    eval v (p.map σ.toRingHom) = 0 := by
  obtain ⟨u,hu,rfl⟩ := hv
  rw [map_eval,hu p hp,map_zero]

end
end ZilberPink.Legendre.RealCM
