import ZilberPink.EllipticFactorRank
import ZilberPink.EllipticFactorSum

/-!
# Orbit dimension of an arbitrary finite sum of elliptic systems
-/

namespace ZilberPink.Legendre.Factors

open Coordinates WeightedVariation
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {I : Type}

abbrev joint (U : Fin d → WeightedVariation M 1) := sum (List.ofFn U)

def tuple (x : X) (U : Fin d → WeightedVariation M 1) (u : Fin d → I → ℂ)
    (P : ∀ i, Decomposition (U i).V.label ((U i).V.H x x) (u i)) :
    Decomposition (joint U).V.label ((joint U).V.H x x) (fun p : Fin d × I => u p.1 p.2) := by
  induction d with
  | zero => exact Decomposition.empty _
  | succ d ih =>
    let V := fun j : Fin d => U j.succ
    let Q := ih V (fun j => u j.succ) (fun j => P j.succ)
    have he : joint U = (U 0).plus (joint V) := by unfold joint; rw [List.ofFn_succ]; rfl
    rw [he]
    let f : Fin (d+1) × I → I ⊕ (Fin d × I) := fun p =>
      Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j,p.2)) p.1
    have hf : Function.Surjective f := by
      rintro (i | ⟨j,i⟩)
      · exact ⟨(0,i),rfl⟩
      exact ⟨(j.succ,i),rfl⟩
    refine ((P 0).plus Q).reindex f hf ?_
    rintro ⟨i,k⟩
    induction i using Fin.cases <;> rfl

def elliptic (A : UpperCharts M) : WeightedVariation M 1 := ⟨2,A.variation,rfl⟩

def system (A : Fin d → UpperCharts M) := joint (fun j => elliptic (A j))

def decomposition (A : Fin d → UpperCharts M) (x : X) :
    Decomposition (system A).V.label ((system A).V.H x x) (fun j => (A j).value x x) := by
  let P := tuple x (fun i => elliptic (A i)) (fun i (_ : Unit) => (A i).value x x)
    (fun i => Decomposition.single ((A i).pos x x ((A i).covers x)))
  exact P.reindex (fun i => (i,())) (fun ⟨i,_⟩ => ⟨i,rfl⟩) (fun _ => rfl)

theorem system_rank (A : Fin d → UpperCharts M) (x : X) :
    (system A).V.pointOrbitRank x = (classes (fun j => (A j).value x x)).ncard :=
  (decomposition A x).pointOrbitRank (system A).weight

theorem rank_in_markings (A : Fin d → UpperCharts M) (x : X) (m : Fin d → X)
    (hm : ∀ j, x ∈ (A j).patch (m j)) :
    (system A).V.pointOrbitRank x = (classes (fun j => (A j).value (m j) x)).ncard := by
  have hr (i : Fin d) : Related ((A i).value x x) ((A i).value (m i) x) :=
    ⟨(A i).variation.transition (hm i) ((A i).covers x),(A i).mobius _ _ _ (hm i) ((A i).covers x)⟩
  have he (i j : Fin d) : Related ((A i).value x x) ((A j).value x x) ↔
      Related ((A i).value (m i) x) ((A j).value (m j) x) :=
    ⟨fun h => ((hr i).symm.trans h).trans (hr j),fun h => ((hr i).trans h).trans (hr j).symm⟩
  have hq (i : Fin d) : UpperCharts.QuadraticSlope ((A i).value x x) ↔
      UpperCharts.QuadraticSlope ((A i).value (m i) x) :=
    ((A i).pointOrbitRank_zero_iff ((A i).covers x)).symm.trans ((A i).pointOrbitRank_zero_iff (hm i))
  rw [system_rank]
  simp only [classes,he,hq]

end
end ZilberPink.Legendre.Factors
