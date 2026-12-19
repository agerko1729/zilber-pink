import ZilberPink.PeriodProductFace

/-!
# Normal crossings are preserved by products
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum Segre
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {x : X} {y : T}

def openPair (M : ProjectiveModel X n) (N : ProjectiveModel T m) (U : Set X) (V : Set T) :
    Set (M.Product N) := {x | x.fst ∈ U ∧ x.snd ∈ V}

theorem CoordinateTest.product {U : Set X} {V : Set T}
    (h : M.CoordinateTest U x) (g : N.CoordinateTest V y) :
    (M.segre N).CoordinateTest (M.openPair N U V) ⟨x,y⟩ := by
  obtain ⟨d,k,A,L,hL,hA⟩ := h
  obtain ⟨e,l,B,R,hR,hB⟩ := g
  obtain ⟨C,hC⟩ := A.full_product B
  let a : Vec (d+e) →L[ℂ] Vec d := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd e i)
  let b : Vec (d+e) →L[ℂ] Vec e := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd d i)
  let c : Vec (d+e) →L[ℂ] Vec (k+l) := ContinuousLinearMap.pi (Fin.append
    (fun i : Fin k => (ContinuousLinearMap.proj i).comp (L.comp a))
    (fun i : Fin l => (ContinuousLinearMap.proj i).comp (R.comp b)))
  have hc (t) : c t = Fin.append (L (left t)) (R (right t)) := by
    ext i
    induction i using Fin.addCases <;> simp only [c,ContinuousLinearMap.pi_apply,Fin.append_left,
      Fin.append_right] <;> rfl
  refine ⟨_,_,C,c,?_,?_⟩
  · intro s
    obtain ⟨t,ht⟩ := hL (left s)
    obtain ⟨u,hu⟩ := hR (right s)
    refine ⟨Fin.append t u,?_⟩
    rw [hc,left_append,right_append,ht,hu]
    exact ext_vec (left_append ..) (right_append ..)
  filter_upwards [((a.continuous.continuousAt : ContinuousAt a 0).tendsto).eventually hA,
    ((b.continuous.continuousAt : ContinuousAt b 0).tendsto).eventually hB] with t ha hb
  rw [hC,hc]
  change A.g (a t) ∈ U ∧ B.g (b t) ∈ V ↔ _
  rw [ha,hb,Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl
end
end ZilberPink.Coordinates.ProjectiveModel
