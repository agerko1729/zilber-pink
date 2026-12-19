import ZilberPink.DiskAdelicCurve
import ZilberPink.DiskHeightCover

/-!
# Specializing systems of polynomial equations and projective heights

The arithmetic specialization property is a hypothesis. On an affine
ring of finite type it suffices to retain finitely many exact rational
relations and approximate finitely many ordinary projective heights.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
namespace Adelic
variable {n d : ℕ}
open scoped ENNReal

open scoped NumberField
open Heights

abbrev Equations (m : ℕ) := MvPolynomial (Fin m) ℚ

def Curve.Specializes {L : Type} [Field L] (B : Curve L) : Prop :=
  ∀ (m : ℕ) (u : Equations m →+* L) (eqs : Finset (Equations m)),
    (∀ p ∈ eqs, u p = 0) →
    ∀ (I : Type) (_ : Finite I) (J : I → Type) (_ : ∀ i, Finite (J i))
      (T : (i : I) → J i → Equations m),
      (∀ i, ∃ j, T i j = 1) → ∀ δ : ℝ, 0 < δ →
        ∃ (F : CoeffField) (_ : NumberField F) (ψ : Equations m →+* F),
          (∀ p ∈ eqs, ψ p = 0) ∧
          ∀ i, |Height.logHeight (ψ ∘ T i) / Module.finrank ℚ F - B.tuple (u ∘ T i)| < δ

variable {L : Type} [Field L] [Algebra (K n) L] [FiniteDimensional (K n) L] {P : Distribution n} (S : System P L)

theorem samples_of_specializes (h : (lifted S).Specializes)
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] (φ : R →+* L) : Heights.Samples S φ := by
  classical
  obtain ⟨m,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℚ R)
  let g := f.toRingHom
  obtain ⟨eqs,heqs⟩ := IsNoetherian.noetherian (RingHom.ker g)
  change Ideal.span (eqs:Set (Equations m)) = RingHom.ker g at heqs
  have hz (p) (hp : p ∈ eqs) : (φ.comp g) p = 0 := by
    have ha : p ∈ RingHom.ker g := heqs ▸ Ideal.subset_span hp
    exact (congrArg φ ha).trans φ.map_zero
  let a := fun x : R => if x = 1 then 1 else (hf x).choose
  have ha (x) : g (a x) = x := by
    by_cases hx : x = 1
    · simp [a,hx]
    · simp only [a,if_neg hx]
      exact (hf x).choose_spec
  intro s δ hδ
  let J := fun i : s => (i.val.entries : Type)
  let T := fun (i : s) (j : J i) => a j.val
  have hT (i) : ∃ j, T i j = 1 := ⟨⟨1,i.val.one_mem⟩,by simp [T,a]⟩
  obtain ⟨F,hF,v,hv,hh⟩ := h m (φ.comp g) eqs hz s inferInstance J (fun _ => inferInstance) T hT δ hδ
  have hk : RingHom.ker g ≤ RingHom.ker v := by
    rw [← heqs,Ideal.span_le]
    exact hv
  let ψ := g.liftOfSurjective hf ⟨v,hk⟩
  have hψ (x) : v (a x) = ψ x := by
    have hx := g.liftOfSurjective_comp_apply hf ⟨v,hk⟩ (a x)
    rw [ha] at hx
    exact hx.symm
  refine ⟨F,hF,ψ,fun t ht => ?_⟩
  have hv' : v ∘ T ⟨t,ht⟩ = fun x : t.entries => ψ x.val := funext fun x => hψ x.val
  have hu' : (φ.comp g) ∘ T ⟨t,ht⟩ = fun x : t.entries => φ x.val :=
    funext fun x => congrArg φ (ha x.val)
  rw [arithmetic_eq,← tuple_eq]
  exact hv' ▸ hu' ▸ hh ⟨t,ht⟩

def RationalSpecialization : Prop :=
  ∀ (n : ℕ) (L : Type) [Field L] [Algebra (K n) L] [FiniteDimensional (K n) L],
    ∀ B : Curve L, B.Specializes

theorem RationalSpecialization.heightSampling (h : RationalSpecialization)
    {q : ℕ} (E : CoeffField) [NumberField E] (P : PrimeChart.Spec q) (π : Fin n → Fin q) :
    Affine.HeightSampling E P π := by
  letI := ((algebraMap E (Affine.Ring E P)).comp (algebraMap ℚ E)).toAlgebra
  have : IsScalarTower ℚ E (Affine.Ring E P) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType E (Affine.Ring E P) :=
    Algebra.FiniteType.of_surjective (Affine.mk E P) (Ideal.Quotient.mk_surjective (I:=Affine.ideal E P))
  have : Algebra.FiniteType ℚ (Affine.Ring E P) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ E) inferInstance
  intro A _ hdim M
  letI := A
  obtain ⟨B⟩ := exists_system (L:=Affine.Ext E P) M
  exact ⟨B,samples_of_specializes B (h n _ (lifted B)) _⟩

end Adelic
end FieldCover
end
end ZilberPink.Precision.DiskMoments
