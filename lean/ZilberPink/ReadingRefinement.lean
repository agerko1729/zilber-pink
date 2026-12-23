import ZilberPink.ReadingPlane
import ZilberPink.ReadingBlock
import ZilberPink.GateTangentScore

/-!
# The two-sided ambiguity estimate by refining two readings jointly
-/

/-!
## Balanced readings under changes of coordinates and product projection
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


variable {Ω E Y Z : Type} [Fintype Ω] {e : Ω → E}

theorem Balanced.pull (h : Balanced e) (f : Ω ≃ Ω) : Balanced (e ∘ f) := by
  intro x y
  rw [mass_equiv,mass_equiv,h x y]

theorem Balanced.relabel (h : Balanced e) (f : E ≃ Y) : Balanced (f ∘ e) := by
  classical
  have he (x : E) : mass (f ∘ e) (f x) = mass e x := by
    rw [mass_eq_sum,mass_eq_sum]
    simp only [Function.comp_apply, f.injective.eq_iff]
  intro x y
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨v,rfl⟩ := f.surjective y
  rw [he,he,h u v]

theorem Balanced.fst [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z] {u : Ω → Y × Z}
    (h : Balanced u) : Balanced (Prod.fst ∘ u) := by
  classical
  obtain ⟨A,hA,L,hL⟩ := h.frame
  letI := hA
  have he (x : A × (Y × Z)) : u (L x) = x.2 := by simp [← hL]
  have hs (s : Y) : mass (Prod.fst ∘ u) s = (Fintype.card A : ℝ) * Fintype.card Z := by
    rw [← mass_equiv L, mass_eq_sum]
    simp only [Function.comp_apply,he,Fintype.sum_prod_type]
    have hh (y : Y) : (∑ _ : Z, if y = s then (1:ℝ) else 0) =
        if y = s then (Fintype.card Z : ℝ) else 0 := by split <;> simp_all
    simp only [hh]
    simp
  intro x y
  rw [hs,hs]

end
end ZilberPink.Entropy

/-!
## Tangent distances for nested and independent balanced readings
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


namespace ReadingPlanes
variable {Ω X E B C : Type} [Fintype Ω] [MetricSpace X] [Fintype E] [Fintype B] [Fintype C]
  [Nonempty B] [Nonempty C] (R : ReadingPlanes Ω X)

theorem nested (f : E ≃ B × C) {u : Ω → E} (h : Balanced u) :
    dist (R.ray u) (R.ray (Prod.fst ∘ f ∘ u))^2 =
      Real.log (Fintype.card E) - Real.log (Fintype.card B) := by
  have he : Real.log (Fintype.card E) = Real.log (Fintype.card B) + Real.log (Fintype.card C) := by
    rw [Fintype.card_congr f,Fintype.card_prod,Nat.cast_mul,Real.log_mul]
    all_goals exact (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hv := (R.joint (u := Prod.fst ∘ f ∘ u) (v := Prod.snd ∘ f ∘ u) (h.relabel f)).2
  change dist (R.ray (f ∘ u)) (R.ray (Prod.fst ∘ f ∘ u))^2 = _ at hv
  have hh : R.ray (f ∘ u) = R.ray u := by unfold ray; rw [R.relabel]
  rw [hh] at hv
  linarith only [hv,he]

theorem independent {u : Ω → B} {v : Ω → C} (hu : Balanced u) (hv : UniformSplit u v) :
    dist (R.ray u) (R.ray v)^2 = Real.log (Fintype.card B) + Real.log (Fintype.card C) :=
  (R.joint (hv.balanced_joint hu)).1

end ReadingPlanes

end
end ZilberPink.Entropy

/-!
## Constructing the measured shear in the rescaled space of a reading apartment
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section

open Trace Rectangle HasMidpoints
variable {D X : Type} [Fintype D] [DecidableEq D] [MetricSpace X] {t s : ℕ}

abbrev Upper (D : Type) (s : ℕ) := Wire D → ZMod (2^s)

theorem full_balanced (f : Labels D t s ≃ Labels D t s) : Balanced (upperLabels ∘ f) :=
  (show Balanced (upperLabels (ι := Wire D) (t := t) (s := s)) from
    fun a b => (mass_upperLabels a).trans (mass_upperLabels b).symm).pull f

theorem digit_balanced (e : D) (f : Labels D t s ≃ Labels D t s) : Balanced (readDigit e ∘ f) :=
  ((full_balanced f).relabel (Equiv.funSplitAt (false,some e) (ZMod (2^s)))).fst

namespace ReadingPlanes
variable (R : ReadingPlanes (Labels D t s) X)

def ShearBound : Prop := ∀ v w : D → Label t s, dist (R.read (readShear v)) (R.read (readShear w)) ≤
    Real.sqrt (uniformConditional (readShear v) (readShear w)) +
    Real.sqrt (uniformConditional (readShear w) (readShear v))

/-- The underlying metric space is the ambient pointed ultralimit of
    the dyadic rescalings, so it has midpoints. -/
def measured (e : D) (hb : R.ShearBound) : DigitMeasurement D e t s where
  X := (zoom R.a).Point
  A := {
    mids := R.H.zoom_midpoints R.a
    full := fun f => R.ray (upperLabels ∘ f)
    part := fun f => R.ray (readDigit e ∘ f)
    normSq := Real.log (Fintype.card (Upper D s))
    nested := fun f => by
      have h := R.nested (Equiv.funSplitAt (false,some e) (ZMod (2^s))) (full_balanced f)
      rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
      exact h
    cross := fun f g h => by
      rw [R.independent (full_balanced f) h,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    independent := fun f g h => by
      rw [R.independent (digit_balanced e f) h,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      ring
    ambiguity := fun v w => (R.H.log_dist R.a _ _).trans (hb v w) }

end ReadingPlanes

end
end ZilberPink.Entropy

/-! ## Joint refinement -/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


namespace ReadingPlanes
variable {Ω X : Type} [Fintype Ω] [MetricSpace X] (R : ReadingPlanes Ω X)

/-- Only distances from a full reading to its refinement are prescribed.
    No compatibility of triple metric products is required. -/
def Refinements : Prop :=
  ∀ {B C : Type} [Fintype B] [Fintype C] (f : Ω → B) (g : Ω → C),
    dist (R.read f) (R.read (fun x => (f x,g x))) ^ 2 = uniformConditional f g

variable {B C : Type} [Fintype B] [Fintype C]

theorem Refinements.upper (h : R.Refinements) (f : Ω → B) (g : Ω → C) :
    dist (R.read f) (R.read g) ≤ Real.sqrt (uniformConditional f g) + Real.sqrt (uniformConditional g f) := by
  have he : R.read (fun x => (g x,f x)) = R.read (fun x => (f x,g x)) :=
    R.relabel (fun x => (f x,g x)) (Equiv.prodComm _ _)
  rw [← h f g,← h g f,he,Real.sqrt_sq dist_nonneg,Real.sqrt_sq dist_nonneg,dist_comm (R.read g)]
  exact dist_triangle _ _ _

variable {D : Type} [Fintype D] [DecidableEq D] {t s : ℕ}
  {T : ReadingPlanes (Labels D t s) X}

theorem Refinements.shearBound (h : T.Refinements) : T.ShearBound :=
  fun _ _ => h.upper T _ _

end ReadingPlanes

end
end ZilberPink.Entropy
