import ZilberPink.EllipticFactorTuple
import ZilberPink.CorrespondencePointArithmetic

/-!
# Orbit dimension of finite tuples of Legendre parameters
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts
noncomputable section

variable {I : Type}

def periods (u : I → ℂ) (i : I) : ℂ := (Patch.pick (u i)).value (u i)

def parameterClasses (u : I → ℂ) : Set (Set I) :=
  (fun i => {j | PeriodMatch (u i) (u j)}) '' {i | u i ∉ exceptional}

theorem classes_periods (u : I → ℂ) (h : ∀ i, u i ∉ twice) :
    classes (periods u) = parameterClasses u := by
  have he (i : I) : QuadraticSlope (periods u i) ↔ u i ∈ exceptional := by
    have hi : u i ≠ 0 ∧ u i ≠ 1 := by simpa [twice] using h i
    exact ⟨fun k => ⟨hi.1,hi.2,k⟩,fun k => k.2.2⟩
  simp only [classes,he]
  rfl

theorem parameterClasses_conjugate (u : I → ℂ) (h : ∀ i, u i ∉ twice) (σ : ℂ ≃+* ℂ) :
    parameterClasses (σ ∘ u) = parameterClasses u := by
  have he (i j : I) := periodMatch_invariant σ (h i) (h j)
  have hh (i : I) := exceptional_invariant σ (u i)
  simp only [parameterClasses,Function.comp_apply,he,hh]

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {W : WeightedVariation M 1} {u : X → I → ℂ}

/-- A presentation by elliptic quotients at each point. -/
structure Parameters (W : WeightedVariation M 1) (u : X → I → ℂ) where
  avoids : ∀ x i, u x i ∉ twice
  factors : ∀ x, Decomposition W.V.label (W.V.H x x) (periods (u x))

theorem Parameters.rank [Finite I] (P : Parameters W u) (x : X) :
    W.V.pointOrbitRank x = (parameterClasses (u x)).ncard := by
  rw [(P.factors x).pointOrbitRank W.weight,classes_periods _ (P.avoids x)]

def ofParameters (A : Fin d → Parameter M) :
    Parameters (system (fun i => (A i).charts)) (fun x i => (A i).f x) where
  avoids x i := by simp [twice,(A i).nonzero x,(A i).ne_one x]
  factors x := decomposition _ x

def pair (A B : Parameter M) : WeightedVariation M 1 :=
  (elliptic A.charts).plus (elliptic B.charts)

def pairParameters (A B : Parameter M) : Parameters (pair A B) (fun x => ![A.f x,B.f x]) := by
  let U : Fin 2 → Parameter M := ![A,B]
  have h : system (fun i => (U i).charts) = pair A B := by
    unfold system joint
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,WeightedVariation.sum,WeightedVariation.sum_singleton]
    rfl
  have he : (fun x i => (U i).f x) = fun x => ![A.f x,B.f x] := by
    funext x i
    fin_cases i <;> rfl
  rw [← h,← he]
  exact ofParameters U

end
end ZilberPink.Legendre.Factors
