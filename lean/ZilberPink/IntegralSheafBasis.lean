import ZilberPink.IntegralSheafConstant

/-!
# A local constant sheaf supplies sections forming a basis of each stalk
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

namespace ConstantOn

variable {S : B.Presheaf AddCommGrpCat.{0}} {U : Opens B} (C : ConstantOn S r U)

theorem exists_vector (v : Fiber r) : ∃ s, C.read U le_rfl s = fun _ => v :=
  (C.image U le_rfl _).mpr ((constant_iff _).mpr fun _ => Eventually.of_forall fun _ _ => rfl)

def vectors : Fiber r →+ S.obj (op U) where
  toFun v := (C.exists_vector v).choose
  map_zero' := by
    apply C.inj U le_rfl
    rw [(C.exists_vector 0).choose_spec,map_zero]
    rfl
  map_add' v w := by
    apply C.inj U le_rfl
    rw [(C.exists_vector _).choose_spec,map_add,(C.exists_vector v).choose_spec,(C.exists_vector w).choose_spec]
    rfl

theorem read_vector (v : Fiber r) (x : U) : C.read U le_rfl (C.vectors v) x = v :=
  congrFun (C.exists_vector v).choose_spec x

theorem germ_vector {V : Opens B} (h : V ≤ U) (x : B) (hx : x ∈ V) (s : S.obj (op V)) :
    S.germ V x hx s = S.germ U x (h hx) (C.vectors (C.read V h s ⟨x,hx⟩)) := by
  have hf := (constant_iff _).mp ((C.image V h _).mp (mem_range_self s)) ⟨x,hx⟩
  obtain ⟨T,ht,ho,hxT⟩ := mem_nhds_iff.mp (Filter.inter_mem (V.isOpen.mem_nhds hx) hf)
  let W : Opens B := ⟨T,ho⟩
  let i : W ⟶ V := homOfLE fun _ hy => (ht hy).1
  let j : W ⟶ U := homOfLE (i.le.trans h)
  apply S.germ_ext W hxT i j
  apply C.inj W j.le
  funext y
  rw [C.res i h,C.res j le_rfl,C.read_vector]
  exact (ht y.2).2 (i.le y.2)

end ConstantOn

end LatticeSheaf
end
end ZilberPink.Coordinates
