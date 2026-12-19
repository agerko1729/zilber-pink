import ZilberPink.SPLoci
import ZilberPink.MTListRanks

/-!
# Families in product coordinates

The power input requires each slot to belong to the fiber
over the same parameter. Labels are the actual orbit ranks
and source dimensions of the corresponding subvarieties.
-/

namespace ZilberPink.Coordinates.PackedModels

open Set FiberPower

variable {D B : ModelObj} (P : PackedModels D.X B.X) (A : D.X → Set B.X) {w : ℤ}
    (W : WeightedVariation B.M w) (V : ∀ i, WeightedVariation (P.base i).M w)

def permissible (u : Points D.X B.X) : Prop := ∀ x ∈ u.2, x ∈ A u.1

def input (i : ℕ) : Set (P.base i).X := {x | permissible A (P.pack i x)}

noncomputable def family : Family D.X B.X where
  t := (Order.height (whole D.X)).toNat
  fiber b := B.sets '' inside (A b)
  power i := P.push i '' inside (P.input A i)
  closure := P.cl
  a := P.label (fun i => (V i).V.data.a)
  dim := P.label (fun _ => sdim)
  aB := B.label W.V.data.a
  dimB := B.label sdim

variable {i j : ℕ}

@[simp] theorem a_push (Z : Subvariety (P.base i).X) :
    (P.family A W V).a (P.push i Z) = (V i).V.data.a Z := P.label_push (fun t => (V t).V.data.a) i Z

@[simp] theorem dim_push (Z : Subvariety (P.base i).X) :
    (P.family A W V).dim (P.push i Z) = sdim Z := P.label_push (fun _ => sdim) i Z

@[simp] theorem aB_coe (Z : Subvariety B.X) : (P.family A W V).aB Z = W.V.data.a Z :=
  B.label_apply _ _

@[simp] theorem dimB_coe (Z : Subvariety B.X) : (P.family A W V).dimB Z = sdim Z :=
  B.label_apply _ _

theorem push_point (x : (P.base i).X) : P.push i (ZilberPink.point x) = {P.pack i x} :=
  image_singleton

theorem project_push {f : (P.base i).X → (P.base j).X}
    (hf : (P.base i).M.RegularInCharts (P.base j).M f) (p : Projection)
    (he : ∀ x, P.pack j (f x) = p.run (P.pack i x)) (Z : Subvariety (P.base i).X) :
    (P.family A W V).project p (P.push i Z) = P.push j (hf.imageClosure Z) := by
  have heq : p.run '' (P.pack i '' (Z : Set _)) = P.pack j '' (f '' (Z : Set _)) := by
    rw [image_image, image_image]
    exact congrArg (fun g => g '' (Z : Set _)) (funext fun x => (he x).symm)
  change P.cl (p.run '' (P.pack i '' (Z : Set _))) = _
  rw [heq, P.cl_image]
  rfl

theorem power_optima (i : ℕ) :
    optima (P.family A W V).defect ((P.family A W V).power i) =
      P.push i '' optima (V i).V.data.e (inside (P.input A i)) := by
  change optima _ (P.push i '' _) = _
  rw [optima_on_image]
  have he : (P.family A W V).defect ∘ P.push i = (V i).V.data.e := by
    funext Z
    rw [Function.comp_apply, Family.defect, a_push, dim_push]
    rfl
  rw [he]

theorem fiber_optima (b : D.X) :
    optima (P.family A W V).fiberDefect ((P.family A W V).fiber b) =
      B.sets '' optima W.V.data.e (inside (A b)) := by
  change optima _ (B.sets '' _) = _
  rw [optima_on_image]
  have he : (P.family A W V).fiberDefect ∘ B.sets = W.V.data.e := by
    funext Z
    change (P.family A W V).aB (Z : Set B.X) - (P.family A W V).dimB (Z : Set B.X) = _
    rw [aB_coe, dimB_coe]
    rfl
  rw [he]

/-- Transfer uniform finiteness for sets of tuples back to subvarieties. -/
theorem uniform_of_power (H : Laws (P.family A W V))
    (hc : ∀ i ≤ (P.family A W V).t, ∀ Y ∈ (P.family A W V).power (i + 1), ∃ k : ℕ, ∀ u,
      ((P.family A W V).components Y u).Finite ∧ ((P.family A W V).components Y u).ncard ≤ k)
    (h : let m := (P.family A W V).t + 1
      (optima (V m).V.data.e (inside (P.input A m))).Finite) :
    ∃ k : ℕ, ∀ b, (optima W.V.data.e (inside (A b))).Finite ∧ (optima W.V.data.e (inside (A b))).ncard ≤ k := by
  have hf : (optima (P.family A W V).defect ((P.family A W V).power ((P.family A W V).t + 1))).Finite := by
    rw [power_optima]
    exact h.image _
  obtain ⟨k, hk⟩ := uniform_fiber_optima H hf hc
  refine ⟨k, fun b => ?_⟩
  obtain ⟨hb, he⟩ := hk b
  rw [fiber_optima] at hb he
  rw [ncard_image_of_injective _ B.sets.injective] at he
  exact ⟨hb.of_finite_image B.sets.injective.injOn, he⟩

end ZilberPink.Coordinates.PackedModels
