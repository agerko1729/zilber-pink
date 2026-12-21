import ZilberPink.BKUCrossProducts
import ZilberPink.BKUCrossDivisor
import ZilberPink.AffinePowerJoint

/-!
# Arbitrary lists of punctured lines and variations of a common weight
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation AffineLine ModelObj ProjectiveModel
noncomputable section
open Classical

structure LineSystem (w : ℤ) where
  P : Finset ℂ
  system : WeightedVariation (model P) w

variable {w : ℤ}

def Axis.comp {B C : ModelObj} {f : C.X → B.X}
    (hf : C.M.RegularInCharts B.M f) (a : Axis B w) : Axis C w :=
  ⟨a.P, a.system, a.f ∘ f, a.regular.comp hf⟩

def ambient : List (LineSystem w) → ModelObj
  | [] => origin
  | a :: L => (ambient L).product (base a.P)

def headAxis (a : LineSystem w) (L : List (LineSystem w)) : Axis (ambient (a :: L)) w :=
  ⟨a.P, a.system, fun x => x.snd, (ambient L).M.regular_snd (model a.P)⟩

def tailAxis (a : LineSystem w) {L : List (LineSystem w)} (b : Axis (ambient L) w) :
    Axis (ambient (a :: L)) w :=
  Axis.comp (C := ambient (a :: L)) ((ambient L).M.regular_fst (model a.P)) b

def axes : (L : List (LineSystem w)) → List (Axis (ambient L) w)
  | [] => []
  | a :: L => headAxis a L :: (axes L).map (tailAxis a)

variable (L : List (LineSystem w))

theorem axes_separate (x y : (ambient L).X) (h : ∀ a ∈ axes L, a.f x = a.f y) : x = y := by
  induction L with
  | nil => exact @Subsingleton.elim origin.X _ x y
  | cons a L ih =>
    apply ProjectiveModel.Product.ext
    · apply ih x.fst y.fst
      exact fun b hb => h (tailAxis a b) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
    · exact h (headAxis a L) (List.mem_cons_self ..)

theorem ambient_dimension : sdim (whole (ambient L).X) = (axes L).length := by
  induction L with
  | nil => exact origin_dimension
  | cons a L ih =>
    change sdim (whole ((ambient L).M.Product (model a.P))) = _
    rw [← (ambient L).M.productVariety_whole (model a.P), (ambient L).M.sdim_productVariety, ih,
      sdim_whole a.P, axes, List.length_cons, List.length_map, Nat.cast_add, Nat.cast_one]

theorem axes_large (h : ∀ a ∈ L, LargeMoving a.system.V) : ∀ a ∈ axes L, LargeMoving a.system.V := by
  induction L with
  | nil => simp [axes]
  | cons a L ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h a (List.mem_cons_self ..)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) c hc

theorem retained_mixed_optima (h : ∀ a ∈ L, LargeMoving a.system.V)
    (Y : Subvariety (ambient L).X) :
    {Z ∈ optima (sum (systems (axes L))).V.data.e (inside (Y : Set (ambient L).X)) |
      Retains (axes L) Z Y}.Finite :=
  (finitePairs_of_large (axes_large L h) Y).optima_finite

end
end ZilberPink.Coordinates.LineProduct
