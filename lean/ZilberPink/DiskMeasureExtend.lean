import ZilberPink.DiskMeasureScalar
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Positive extension to bounded tests
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (E : X →ₗ[ℝ] (Vec n → ℝ))

private abbrev Weights := ℝ × ℝ × ℝ

private def test (f : Vec n → ℝ) : (Weights × X) →ₗ[ℝ] (Vec n → ℝ) where
  toFun x z := x.1.2.1 + x.1.2.2*f z + E x.2 z
  map_add' x y := by ext z; simp; ring
  map_smul' r x := by ext z; simp; ring

private def partialMap (M ρ : ℝ) : (Weights × X) →ₗ.[ℝ] ℝ where
  domain := (LinearMap.snd ℝ Weights X).ker
  toFun := {
    toFun := fun x => x.val.1.1*M + x.val.1.2.1 + x.val.1.2.2*ρ
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }

private theorem test_bdd (hf : ∀ z, f z ∈ Set.Icc 0 1) (hE : ∀ x, ∃ B, ∀ z, |E x z| ≤ B)
    (x : Weights × X) : ∃ B, 0 ≤ B ∧ ∀ z, -B ≤ test E f x z := by
  obtain ⟨A,hA⟩ := hE x.2
  refine ⟨|x.1.2.1| + |x.1.2.2| + |A|,by positivity,fun z => ?_⟩
  have h₁ : |x.1.2.2*f z| ≤ |x.1.2.2| := by
    rw [abs_mul,abs_of_nonneg (hf z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf z).2
  change _ ≤ x.1.2.1 + x.1.2.2*f z + E x.2 z
  linarith only [neg_abs_le x.1.2.1,(abs_le.mp h₁).1,(abs_le.mp ((hA z).trans (le_abs_self _))).1]

private def positiveCone (hf : ∀ z, f z ∈ Set.Icc 0 1) (hE : ∀ x, ∃ B, ∀ z, |E x z| ≤ B) :
    ConvexCone ℝ (Weights × X) where
  carrier := {x | Cone x.1.1 (test E f x)}
  add_mem' x hx y hy := by
    change Cone (x.1.1+y.1.1) (test E f (x+y))
    rw [map_add]
    exact Cone.add hx hy
  smul_mem' r hr x hx := by
    change Cone (r*x.1.1) (test E f (r • x))
    rw [map_smul]
    obtain ⟨B,hB,h⟩ := test_bdd E hf hE x
    exact Cone.scale hx hB h hr

theorem extend {M ρ : ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 1) (h : Positive f M ρ)
    (hE : ∀ x, ∃ B, ∀ z, |E x z| ≤ B) :
    ∃ Λ : X →ₗ[ℝ] ℝ, ∀ (d a b : ℝ) (x : X), Cone d (fun z => a+b*f z+E x z) →
      0 ≤ d*M+a+b*ρ+Λ x := by
  let A := partialMap (X:=X) M ρ
  let S := positiveCone E hf hE
  have he (x : A.domain) (hx : (x.val : Weights × X) ∈ S) : 0 ≤ A x := by
    have h₀ : x.val.2 = 0 := x.property
    change Cone x.val.1.1 (fun z => x.val.1.2.1+x.val.1.2.2*f z+E x.val.2 z) at hx
    simp only [h₀,map_zero,Pi.zero_apply,add_zero] at hx
    exact hx.positive h
  have hd (y : Weights × X) : ∃ x : A.domain, x.val+y ∈ S := by
    obtain ⟨B,_,hB⟩ := test_bdd E hf hE y
    let v : Weights × X := ((-y.1.1,B,0),0)
    refine ⟨⟨v,rfl⟩,?_⟩
    change Cone (-y.1.1+y.1.1) (test E f (v+y))
    rw [map_add]
    refine cone_nonneg (by linarith) fun z => ?_
    have : test E f v z = B := by simp [test,v]
    rw [Pi.add_apply,this]
    linarith [hB z]
  obtain ⟨l,hl,hpos⟩ := riesz_extension S A he hd
  refine ⟨l.comp (LinearMap.inr ℝ Weights X),fun d a b x hx => ?_⟩
  have h₀ : l ((d,a,b),0) = d*M+a+b*ρ := hl ⟨((d,a,b),0),rfl⟩
  have h₁ : 0 ≤ l ((d,a,b),x) := hpos _ hx
  rw [show ((d,a,b),x) = ((d,a,b),0) + (0,x) by simp, map_add,h₀] at h₁
  exact h₁

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
