import ZilberPink.ParallelAlphabet
import ZilberPink.PunctureTowerPullback

/-!
# The affine coordinates shared by all parallel slices
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

open MvPolynomial PrimeChart.ArithmeticProjection

def position (u : F.region) : Vec (n+1) :=
  Fin.cons (eval (F.proj u).val A.param) (M.chart F.j (M.value u.val))

def horizontal (i : Fin (d+1)) : Pol (n+1) := rename Fin.succ (F.equations i)

def pole : Pol (n+1) := bind₁ F.horizontal F.p

def shift (i : Fin (d+1)) : Pol (n+1) := F.horizontal i - C (A.v i) * MvPolynomial.X 0

def offsetMap (v : Vec (n+1)) : Vec d := fun i => eval v (F.shift A i.succ)

theorem eval_horizontal (v : Vec (n+1)) (i) : eval v (F.horizontal i) = eval (Fin.tail v) (F.equations i) :=
  eval_rename ..

theorem eval_pole (v : Vec (n+1)) : eval v F.pole = eval (values F.horizontal v) F.p :=
  eval₂Hom_bind₁ (RingHom.id ℂ) v F.horizontal F.p

theorem eval_shift (v : Vec (n+1)) (i) : eval v (F.shift A i) = eval v (F.horizontal i) - A.v i * v 0 := by
  simp only [shift,map_sub,map_mul,eval_C,eval_X]

theorem position_values (u : F.region) : values F.horizontal (F.position A u) = (F.proj u).val :=
  funext fun i => (F.eval_horizontal _ i).trans (F.eval_proj u i).symm

theorem position_iff (v : Vec (n+1)) :
    v ∈ range (F.position A) ↔ eval v F.pole ≠ 0 ∧ eval v (F.shift A 0) = 0 ∧
      ∀ p ∈ F.relations, eval (Fin.tail v) p = 0 := by
  have he : eval v (F.shift A 0) = 0 ↔ eval (values F.horizontal v) A.param = v 0 := by
    rw [eval_shift,sub_eq_zero,ParallelSlices.param,map_mul,eval_X,eval_C,← div_eq_mul_inv,div_eq_iff A.ne,mul_comm]
    rfl
  rw [he,eval_pole]
  constructor
  · rintro ⟨u,rfl⟩
    rw [position_values]
    exact ⟨(F.proj u).property,rfl,((F.graph (F.proj u) _).mp ⟨u,rfl,rfl⟩).1⟩
  rintro ⟨hp,hv,hh⟩
  let t := (⟨values F.horizontal v,hp⟩ : {t : Vec (d+1) // eval t F.p ≠ 0})
  obtain ⟨u,hu,he⟩ := (F.graph t _).mpr ⟨hh,fun i => (F.eval_horizontal v i).symm⟩
  exact ⟨u,by rw [position,hu,he,hv,Fin.cons_self_tail]⟩

theorem offset_position (u : F.region) :
    F.offsetMap A (F.position A u) = Fin.tail ((PolynomialOpen.tilt A.v A.ne).symm (F.proj u).val) := by
  ext i
  rw [offsetMap,eval_shift,show eval (F.position A u) (F.horizontal i.succ) = _ from congrFun (F.position_values A u) i.succ]
  simp [PolynomialOpen.tilt,Fin.tail,position,ParallelSlices.param,div_eq_mul_inv]

theorem cut_offset (a : A.offsets) (u : F.region) :
    M.value u.val ∈ F.cut (A.line a) ↔ F.offsetMap A (F.position A u) = a.val := by
  rw [cut_iff,valueAt_eq]
  have he (i) : (F.proj u).val i = (A.line a).vector (eval (F.proj u).val (A.line a).param) i ↔
      eval (F.position A u) (F.shift A i) = (Fin.cons 0 a.val : Vec (d+1)) i := by
    rw [eval_shift,sub_eq_iff_eq_add,mul_comm,show eval (F.position A u) (F.horizontal i) = _ from
      congrFun (F.position_values A u) i]
    rfl
  refine ⟨fun h => funext fun i => (he _).mp (congrFun h i.succ),fun h => funext fun i => (he i).mpr ?_⟩
  cases i using Fin.cases
  · exact ((F.position_iff A _).mp (mem_range_self _)).2.1
  exact congrFun h _

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
