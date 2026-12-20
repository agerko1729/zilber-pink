import ZilberPink.HeckeDegreeUniform
import ZilberPink.HeckeDegreeRegular

/-!
# Polynomial bounds for moving matches and fixed parameters

The exponent depends on the fixed family. The budget is the
chart cost of the component, independent of the chosen generic point.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set AffineLine Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : I → X → Space twice}
local notation "ι" => algebraMap (algebraicClosure ℚ ℂ) ℂ

open scoped Topology
variable {hM : M.StableOverAlgebraics}

def jPair (f : I → X → Space twice) (i j : I) (x : X) : Vec 2 :=
  ![jInvariant (values f x i),jInvariant (values f x j)]

def Frozen (f : I → X → Space twice) (Y : Subvariety X) (i : I) : Prop :=
  ∀ y ∈ (Y : Set X), ∀ z ∈ (Y : Set X), values f y i = values f z i

theorem thin_pair {Y : Subvariety X} {u : I → ℂ} (hp : Pattern f Y u)
    {i j : I} (he : PeriodMatch (u i) (u j)) (x : X) :
    jPair f i j '' (Y : Set X) ∉ 𝓝 (jPair f i j x) := by
  obtain ⟨G,hG,hY⟩ := hp.curve i j he
  let a := jInvariant (values f x i)
  let b := jInvariant (values f x j)
  let g : ℂ → Vec 2 := fun w => ![a,w]
  have hc : Continuous g := continuous_pi fun k => by fin_cases k <;> fun_prop
  intro h
  have hv := infinite_of_mem_nhds b ((hc.continuousAt (x:=b)).preimage_mem_nhds h)
  have hf := ((finite_jInvariant_fiber a).biUnion (fun t _ => G.finite_slice hG 0 t)).image
    (fun t => jInvariant (PeriodSquare.coords t 1))
  apply hv (hf.subset ?_)
  rintro z ⟨y,hy,he⟩
  have hi : values f y i ≠ 0 ∧ values f y i ≠ 1 := by simpa [values,twice] using coord_notMem (f i y)
  exact ⟨edge f i j y,mem_iUnion₂.mpr ⟨_,⟨hi.1,hi.2,congrFun he 0⟩,hY _ hy,rfl⟩,congrFun he 1⟩

namespace ArithmeticParameters

variable (h : ArithmeticParameters hM f)
include h

theorem frozen_of_algebraic {Y : Subvariety X} {x : X} (hx : (Y : Set X) ⊆ M.arithmeticClosure {x})
    {i : I} (hi : IsAlgebraic ℚ (values f x i)) : Frozen f Y i :=
  fun _ hy _ hz => (h.fixed hx hi _ hy).trans (h.fixed hx hi _ hz).symm

variable [IrreducibleSpace X] [Finite I]

theorem moving_index :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      ∀ {x : X}, x ∈ (Y : Set X) → (Y : Set X) ⊆ M.arithmeticClosure {x} → ∀ i j,
      ¬ (Frozen f Y i ∧ Frozen f Y j) →
        matchIndex (values f x i) (values f x j) ≤ (2 + M.chartCost Y)^N := by
  have he (ij : I × I) (v : Fin 2) : M.ScalarEquations (fun x => jPair f ij.1 ij.2 x v) ι := by
    fin_cases v
    · exact h.j_equations ij.1
    · exact h.j_equations ij.2
  choose d hd using fun ij => hM.image_equation_bound (he ij)
  obtain ⟨N,hN⟩ := Finite.exists_le d
  refine ⟨N,fun {Y} hY {x} hx hx' i j hn => ?_⟩
  by_cases ht : 0 < matchIndex (values f x i) (values f x j)
  swap
  · omega
  have hm := (matchIndex_pos_iff (coord_notMem (f i x)) (coord_notMem (f j x))).mp ht
  obtain ⟨p,hp,hne,heq⟩ := hd (i,j) _ Y x ((M.chartCost_le_iff hY _).mp le_rfl) hx hx'
    (thin_pair (h.pattern hx') (i:=i) (j:=j) hm x)
  have htr : ¬ IsAlgebraic ℚ (values f x i) ∨ ¬ IsAlgebraic ℚ (values f x j) := by
    by_contra! he
    exact hn ⟨h.frozen_of_algebraic hx' he.1,h.frozen_of_algebraic hx' he.2⟩
  exact ((matchIndex_le_degree htr hne ((Precision.exists_test_iff p).mp ⟨_,hp⟩) heq).trans
    (p.degreeOf_le_totalDegree 1)).trans ((Precision.totalDegree_le_of_test hp).trans
      (Nat.pow_le_pow_right (by omega) (hN (i,j))))

theorem fixed_cost :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      ∀ {x : X}, x ∈ (Y : Set X) → ∀ i, Frozen f Y i → Cost (values f x i) ((2+M.chartCost Y)^N) := by
  choose d hd using fun i : I => hM.constant_image_cost (f:=fun y (_ : Fin 1) => values f y i)
    (fun _ => h.equations i)
  obtain ⟨N,hN⟩ := Finite.exists_le d
  refine ⟨N,fun {Y} hY {x} hx i hi => ?_⟩
  have he := hd i _ Y x ((M.chartCost_le_iff hY _).mp le_rfl) hx fun y hy => funext fun _ => hi y hy x hx
  exact Cost.mono he (Nat.pow_le_pow_right (by omega) (hN i))

end ArithmeticParameters
end
end ZilberPink.Legendre.IsogenyHeight
