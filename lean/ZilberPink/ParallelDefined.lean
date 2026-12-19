import ZilberPink.ParallelField
import ZilberPink.ParallelPlane
import ZilberPink.ParallelMarking

/-!
# Arithmetic definition of a moving slice at a prescribed point
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
    (a : A.offsets)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

variable {T : SubfieldQ}

theorem marked (hE : D.E ≤ embedded T) (ha : ∀ i, a.val i ∈ embedded T)
    (x : F.slice (A.line a)) (hx : ∀ i, (F.curve (A.line a)).planeModel.F.pos ((F.model (A.line a)).point x) i ∈ embedded T) :
    Model.Defined T ((F.curve (A.line a)).planeMark x) := by
  classical
  let q := fun i : Fin d => F.shift A i.succ - C (a.val i)
  let S := insert (F.shift A 0) (D.D ∪ Finset.univ.image q)
  have hq (v : Vec (n+1)) (i : Fin d) : eval v (q i) = 0 ↔ F.offsetMap A v i = a.val i := by
    dsimp only [q]
    rw [map_sub,eval_C,sub_eq_zero]
    rfl
  refine ⟨hx,S,?_,fun v => ?_⟩
  · intro p hp e
    change p.coeff e ∈ embedded T
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hE (D.shift _ _)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hE (D.coeff _ hp _)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    dsimp only [q]
    rw [coeff_sub]
    apply (embedded T).sub_mem (hE (D.shift _ _))
    rw [coeff_C]
    split
    · exact ha i
    · exact (embedded T).zero_mem
  rw [F.range_slice A a]
  constructor
  · rintro ⟨hv,he⟩
    have h₀ := ((F.position_iff A v).mp hv).2.1
    obtain ⟨hn,hd⟩ := (D.equations v).mp hv
    refine ⟨(F.pole_iff A a v h₀ he).mp hn,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h₀
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hd _ hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (hq v i).mpr (congrFun he i)
  rintro ⟨ht,hv⟩
  have h₀ := hv _ (Finset.mem_insert_self ..)
  have he : F.offsetMap A v = a.val := funext fun i => (hq v i).mp (hv _ (by simp [S]))
  exact ⟨(D.equations v).mpr ⟨(F.pole_iff A a v h₀ he).mpr ht,fun p hp => hv _ (by simp [S,hp])⟩,he⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
