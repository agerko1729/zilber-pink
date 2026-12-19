import ZilberPink.BBTLegendreTarget
import ZilberPink.AffinePrincipalModel
import ZilberPink.SPProjection

/-!
# The affine plane as a target of two regular modular invariants
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates Set Function AffineLine
noncomputable section

abbrev unitPolynomial : MvPolynomial (Fin 2) ℂ := 1
abbrev Target := AffinePrincipal.model unitPolynomial

def into (w : Vec 2) : AffinePrincipal.part unitPolynomial :=
  AffinePrincipal.into unitPolynomial ⟨w,by simp [AffinePrincipal.region]⟩

def planeCoord : Target.Points ≃ₜ Vec 2 where
  toFun := Subtype.val ∘ (AffinePrincipal.points unitPolynomial).symm
  invFun := Target.point ∘ into
  left_inv y := (AffinePrincipal.points unitPolynomial).apply_symm_apply y
  right_inv w := congrArg Subtype.val ((AffinePrincipal.points unitPolynomial).symm_apply_apply ⟨w,by simp [AffinePrincipal.region]⟩)
  continuous_toFun := continuous_subtype_val.comp (AffinePrincipal.points unitPolynomial).symm.continuous
  continuous_invFun := (AffinePrincipal.points unitPolynomial).continuous.comp
    (continuous_id.subtype_mk (by simp [AffinePrincipal.region]))

theorem chart_into (w : Vec 2) : Target.chart 0 (into w) = Fin.cons 1 w := AffinePrincipal.chart_into _ _

theorem target_chart (y : Target.Points) : Target.chart 0 (Target.value y) = Fin.cons 1 (planeCoord y) := by
  obtain ⟨w,rfl⟩ := planeCoord.symm.surjective y
  rw [planeCoord.apply_symm_apply]
  exact chart_into _

private def fromProduct (u : JTarget.Product JTarget) := into ![coord u.fst,coord u.snd]

private theorem regular_fromProduct : (JTarget.segre JTarget).RegularInCharts Target fromProduct := by
  let P := JTarget.segre JTarget
  let k := @Segre.index 2 2
  have hc (y : JTarget.Product JTarget) (i j : Fin 2) :
      P.chart (k 0 0) y (k i j) = ![1,coord y.fst] i * ![1,coord y.snd] j := by
    simp [P,k,ProjectiveModel.chart,ProjectiveModel.segre_rep_index,model]
  intro x
  refine ⟨univ,k 0 0,0,![1,MvPolynomial.X (k 1 0),MvPolynomial.X (k 0 1)],fun _ => 1,
    isOpen_univ,mem_univ _,fun y _ => ⟨(JTarget.segre_nonzero_iff JTarget).mpr ⟨one_ne_zero,one_ne_zero⟩,
    AffinePrincipal.nonzero _ _,fun j => ⟨by simp,?_⟩⟩⟩
  rw [fromProduct,chart_into]
  fin_cases j <;> simp [show JTarget.segre JTarget = P from rfl,hc]

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f g : X → Space twice}

theorem regular_values (hf : M.RegularInCharts (model twice) f) (hg : M.RegularInCharts (model twice) g) :
    M.RegularInCharts Target (fun x => into ![jInvariant (coord (f x)),jInvariant (coord (g x))]) :=
  regular_fromProduct.comp ((regular_jMap.comp hf).segreMk (regular_jMap.comp hg))

def translated {F : Finset ℂ} (a : ℂ) (h : a ∈ F) (h' : a+1 ∈ F) (x : Space F) : Space twice :=
  of ((shifted F a h h').f x) (by simp [twice,(shifted F a h h').nonzero x,(shifted F a h h').ne_one x])

theorem regular_translated {F : Finset ℂ} (a : ℂ) (h : a ∈ F) (h' : a+1 ∈ F) :
    (model F).RegularInCharts (model twice) (translated a h h') := by
  intro x
  refine ⟨univ,0,0,![1,MvPolynomial.X 1-MvPolynomial.C a],fun _ => 1,isOpen_univ,mem_univ _,
    fun y _ => ⟨one_ne_zero,one_ne_zero,fun i => ?_⟩⟩
  fin_cases i <;> simp [translated,shifted]

end
end ZilberPink.Legendre.ModularSquare
