import ZilberPink.ParallelSpace
import ZilberPink.RiemannArithmeticChart
import ZilberPink.RiemannModelPoints

/-!
# Realization of each sliced plane model in the fixed coordinates
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

open MvPolynomial PrimeChart.ArithmeticProjection

variable (a : A.offsets)

theorem position_into (u : (F.model (A.line a)).Points) :
    (F.curve (A.line a)).planeModel.F.pos u = F.position A (F.into (A.line a) u) := by
  ext i
  cases i using Fin.cases
  · exact F.valueAt_eq (A.line a) _
  · rfl

theorem range_slice (v : Vec (n+1)) :
    v ∈ range (F.curve (A.line a)).planeModel.F.pos ↔ v ∈ range (F.position A) ∧ F.offsetMap A v = a.val := by
  let L := A.line a
  constructor
  · rintro ⟨u,rfl⟩
    rw [position_into]
    exact ⟨mem_range_self _,(F.cut_offset A a _).mp ((F.model L).value u).property.2⟩
  rintro ⟨⟨u,rfl⟩,he⟩
  let x : F.slice L := ⟨M.value u.val,u.property,(F.cut_offset A a u).mpr he⟩
  exact ⟨(F.model L).point x,F.position_into A a _⟩

scoped instance [IrreducibleSpace X] : PathConnectedSpace (F.curve (A.line a)).planeModel.Ω := F.connected_slice _

theorem affine_slice [IrreducibleSpace X] (v : Vec (n+1)) :
    v ∈ (F.curve (A.line a)).planeModel.F.affine ↔ v ∈ range (F.position A) ∧ F.offsetMap A v = a.val := by
  let G := F.curve (A.line a)
  haveI : PathConnectedSpace G.planeModel.Ω := F.connected_slice (A.line a)
  rw [← range_slice]
  exact ⟨fun h => G.planeModel.F.realized ⟨v,h⟩,by rintro ⟨u,rfl⟩; exact G.planeModel.F.pos_mem u⟩

theorem pole_iff (v : Vec (n+1)) (h₀ : eval v (F.shift A 0) = 0) (he : F.offsetMap A v = a.val) :
    eval v F.pole ≠ 0 ↔ v 0 ∈ punctured (A.line a).P := by
  let L := A.line a
  have h : values F.horizontal v = L.vector (v 0) := by
    funext i
    have h : eval v (F.shift A i) = (Fin.cons 0 a.val : Vec (d+1)) i := by
      cases i using Fin.cases
      · exact h₀
      · exact congrFun he _
    rw [eval_shift,sub_eq_iff_eq_add,mul_comm] at h
    exact h
  rw [eval_pole,h]
  refine ⟨L.valid _,fun hp => ?_⟩
  let z : punctured L.P := ⟨v 0,hp⟩
  exact (show (L.inc z).val = L.vector (v 0) from L.formula z) ▸ (L.inc z).property

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
