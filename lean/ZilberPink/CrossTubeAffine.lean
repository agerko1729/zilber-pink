import ZilberPink.TubeExceptionalMatch
import ZilberPink.ArithmeticLine

/-!
# Full arithmetic matches under a change of affine coordinate
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace ModelObj

def AllFullMatches (A : ModelObj) : Prop :=
  ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z → V.arithmeticFullMatches = univ

theorem allFullMatches_of_stable {A : ModelObj} (hA : A.M.StableOverAlgebraics) : A.AllFullMatches :=
  fun V z hv => eq_univ_of_forall fun x => ⟨A,hA,V,z,hv,x,V.orbitMatch_self x⟩

theorem AllFullMatches.of_surjective {A B : ModelObj} (h : A.AllFullMatches) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (ho : Surjective f) : B.AllFullMatches := by
  intro V z hv
  let W := WeightedVariation.pullback hf V
  obtain ⟨t,ht⟩ := ho z
  have he := h W t ((V.V.pullback_fullMonodromyLie_iff_of_dense hf ho.denseRange t).mpr (hv.at_point _))
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨u,rfl⟩ := ho y
  exact (show u ∈ W.arithmeticFullMatches from he.ge (mem_univ _))

end ModelObj

namespace AffineLine

abbrev FullMatches (P : Finset ℂ) := (ClosedFamily.plane P).AllFullMatches

theorem fullMatches_of_algebraic {P : Finset ℂ} (hP : ∀ z ∈ P, IsAlgebraic ℚ z) : FullMatches P :=
  ModelObj.allFullMatches_of_stable (A:=ClosedFamily.plane P) (stable_of_algebraic hP)

theorem fullMatches_of_not_exceptional {P : Finset ℂ} (h : ¬ TubeModel.AlwaysExceptional P) : FullMatches P := by
  unfold TubeModel.AlwaysExceptional at h
  push Not at h
  obtain ⟨w,hw,D,hy⟩ := h
  exact fun V _ hV => D.fullMatches hw hy V hV

variable {P Q : Finset ℂ} {a b : ℂ}

theorem fullMatches_of_affine (ha : a ≠ 0) (hP : ∀ t : ℂ, a*t+b ∈ P ↔ t ∈ Q) (h : FullMatches Q) :
    FullMatches P := by
  let f : Space Q → Space P := fun x => of (a*coord x+b) ((hP _).not.mpr (coord_notMem x))
  have hf : (model Q).RegularInCharts (model P) f := by
    let p : Fin 2 → MvPolynomial (Fin 2) ℂ := ![1,MvPolynomial.C a * MvPolynomial.X 1 + MvPolynomial.C b]
    refine fun _ => ⟨univ,0,0,p,fun _ => 1,isOpen_univ,mem_univ _,fun x _ => ⟨by simp,by simp,?_⟩⟩
    intro i
    fin_cases i <;> simp [f,p]
  have ho : Surjective f := by
    intro y
    let t := (coord y-b)/a
    have ht : a*t+b = coord y := by unfold t; field_simp; ring
    have hq : t ∉ Q := fun hq => coord_notMem y (ht ▸ (hP t).mpr hq)
    exact ⟨of t hq,coord_injective ht⟩
  exact ModelObj.AllFullMatches.of_surjective (B:=ClosedFamily.plane P) h hf ho

theorem fullMatches_iff_of_affine (ha : a ≠ 0) (hP : ∀ t : ℂ, a*t+b ∈ P ↔ t ∈ Q) :
    FullMatches P ↔ FullMatches Q := by
  refine ⟨fullMatches_of_affine (b:= -(a⁻¹*b)) (inv_ne_zero ha) ?_,fullMatches_of_affine ha hP⟩
  intro z
  rw [← hP,show a*(a⁻¹*z + -(a⁻¹*b))+b = z by field_simp;ring]

end AffineLine
end
end ZilberPink.Coordinates
