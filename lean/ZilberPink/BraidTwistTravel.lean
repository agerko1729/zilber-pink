import ZilberPink.BraidTwistPlane
import ZilberPink.DivisorGeometryParallel
import ZilberPink.YPLift

/-! Ordinary transport through three Legendre charts along successive subpaths. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def tag (x : Surface) := Patch.pick (param x.val)

theorem tag_covers (x : Surface) : param x.val ∈ (tag x).region := by
  have h := (off _).mp x.property
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact Patch.covers h.1 h.2

def rep : Patch.G →* Mat 2 where
  toFun g := g.val.map (Int.castRingHom ℂ)
  map_one' := by simp
  map_mul' u v := by simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.map_mul]

def change (y x : Surface) := Patch.transition (tag y) (tag x) (param y.val)

@[simp] theorem change_self (x : Surface) : change x x = 1 := by simp [change,Patch.transition]

variable {x y z : Surface}

def travel (γ : Path x y) := (system.transportChange (γ.map (classicalLine sites).continuous)).l

theorem travel_trans (γ : Path x y) (δ : Path y z) : travel (γ.trans δ) = travel δ * travel γ := by
  unfold travel
  rw [Path.map_trans,Variation.transportChange_trans_mul,RationalChange.mul_l]

theorem travel_homotopic {γ δ : Path x y} (h : γ.Homotopic δ) : travel γ = travel δ :=
  congrArg RationalChange.l (system.transportChange_homotopic (h.map ⟨_,(classicalLine sites).continuous⟩))

theorem travel_segment (γ : Path x y) (i : Surface)
    (h : ∀ t, param (γ t).val ∈ (tag i).region) : travel γ = rep (change y i * (change x i)⁻¹) := by
  let η := γ.map (classicalLine sites).continuous
  let j := of i.val i.property
  have hi (t) : (model sites).value (η t) ∈ system.patch j := by
    change param (γ t).val - 0 ∈ (Patch.pick (param i.val - 0)).region
    simpa only [sub_zero] using h t
  have hx := hi 0
  have hy := hi 1
  rw [Path.source] at hx
  rw [Path.target] at hy
  change (system.transportChange η).l = _
  rw [system.transportChange_in η hi hx hy]
  let s := fun t : Surface => param t.val - 0
  let k := fun t => Patch.pick (s t)
  change rep (Patch.transition (k y) (k i) (s y)) * rep (Patch.transition (k i) (k x) (s x)) = _
  rw [←map_mul]
  congr 1
  simp [k,s,change,tag,Patch.transition]

theorem travel_subpath (γ : Path x y) (a b : I) (hab : a ≤ b) (i : Surface)
    (h : ∀ t ∈ Icc a b, param (γ t).val ∈ (tag i).region) :
    travel (γ.subpath a b) = rep (change (γ b) i * (change (γ a) i)⁻¹) := by
  apply travel_segment
  intro s
  have ht := (γ.range_subpath_of_le _ _ hab) ▸ mem_range_self (f := γ.subpath a b) s
  obtain ⟨t,ht,he⟩ := ht
  rw [←he]
  exact h t ht

theorem travel_three (γ : Path x y) (a b : I) :
    travel γ = travel (γ.subpath b 1) * travel (γ.subpath a b) * travel (γ.subpath 0 a) := by
  have h : travel γ = travel (γ.subpath 0 1) := by
    rw [γ.subpath_zero_one]
    exact congrArg RationalChange.l (system.transportChange_eq_of_same _ _ (fun _ => rfl))
  rw [h,←travel_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 a 1⟩,travel_trans,
    ←travel_homotopic ⟨Path.Homotopy.subpathTransSubpath γ a b 1⟩,travel_trans]

theorem travel_round (γ : Path x x) (a b : I) (hab : a ≤ b) (i : Surface)
    (h₀ : ∀ t ∈ Icc 0 a, param (γ t).val ∈ (tag x).region)
    (h : ∀ t ∈ Icc a b, param (γ t).val ∈ (tag i).region)
    (h₁ : ∀ t ∈ Icc b 1, param (γ t).val ∈ (tag x).region)
    (ha : 0 < (param (γ a).val).im) (hb : (param (γ b).val).im < 0) :
    travel γ = rep (Patch.sheet (-unit) (tag x) *
      ((Patch.sheet (-unit) (tag i))⁻¹ * Patch.sheet unit (tag i)) * (Patch.sheet unit (tag x))⁻¹) := by
  rw [travel_three γ a b,travel_subpath γ b 1 b.property.2 _ h₁,travel_subpath γ _ _ hab _ h,
    travel_subpath γ 0 a a.property.1 _ h₀,γ.source,γ.target,change_self,inv_one,one_mul,mul_one,
    ←map_mul,←map_mul]
  apply congrArg rep
  simp only [change,Patch.transition,Patch.shift,if_pos ha,if_neg (not_lt_of_ge hb.le)]
  group

end
end ZilberPink.BraidTwist
