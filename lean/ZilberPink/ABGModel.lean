import ZilberPink.ABGCount
import ZilberPink.ABGPacket
import ZilberPink.ABGLevel

/-!
# A finite model of the short-band calculation

Here the objects in translated copies are defined by
transporting one finite group. This verifies the elementary
size laws and their compatibility. The construction does
not choose embeddings, realize the jet filtration, or
supply arithmetic estimates on the sizes.
-/

/-!
## A concrete model using subgroups of finite products

At stage j the support of the subgroup is restricted to
positions below j. A family of coordinate maps induces
filtered maps to the full image subgroups.
-/

namespace ZilberPink.DyadicOrbit

noncomputable section

variable {b q : ℕ} {X Y : Fin b → Type} [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]

variable (G : AddSubgroup (∀ j, X j))

def cut (k : Fin (b+1)) : AddSubgroup G where
  carrier := {x | ∀ j : Fin b, k.val ≤ j.val → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy j hj := by change x.val j + y.val j = 0; rw [hx j hj,hy j hj,add_zero]
  neg_mem' {x} hx j hj := by change -(x.val j) = 0; rw [hx j hj,neg_zero]

def productFiltration : Filtration G X where
  stage := cut G
  first := bot_unique fun x hx => Subtype.ext (funext fun j => hx j (Nat.zero_le _))
  last := top_unique fun x _ j h => (Nat.not_le.mpr j.isLt h).elim
  increasing j _ hx k hk := hx k ((Nat.le_succ j.val).trans hk)
  project j := { toFun := fun x => x.val.val j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  previous j x := by
    constructor
    · intro h k hk
      rcases Nat.eq_or_lt_of_le hk with he | ht
      · have he' : j = k := Fin.ext he
        subst k
        exact h
      · exact x.property k ht
    · exact fun h => h _ le_rfl

variable (f : ∀ j, X j →+ Y j)

def productMap : (∀ j, X j) →+ (∀ j, Y j) where
  toFun x j := f j (x j)
  map_zero' := funext fun j => (f j).map_zero
  map_add' _ _ := funext fun j => (f j).map_add _ _

theorem product_grade_le (j : Fin b) :
    ((f j).comp ((productFiltration G).project j)).range ≤
      ((productFiltration (G.map (productMap f))).project j).range := by
  rintro _ ⟨x,rfl⟩
  let y : G.map (productMap f) := ⟨productMap f x.val.val,⟨x.val.val,x.val.property,rfl⟩⟩
  have hy : y ∈ cut (G.map (productMap f)) j.succ := by
    intro k hk
    change f k (x.val.val k) = 0
    rw [x.property k hk,map_zero]
  exact ⟨⟨y,hy⟩,rfl⟩

variable [∀ j, Finite (X j)] [∀ j, Finite (Y j)]

def productMeasurements (u : Fin q → ∀ j, X j →+ Y j) : Measurements q X Y :=
  finiteMeasurements (productFiltration G) (fun i => productFiltration (G.map (productMap (u i))))
    (fun i j => ((u i j).comp ((productFiltration G).project j)).range) (fun i j => product_grade_le G (u i) j)

theorem product_push (u : Fin q → ∀ j, X j →+ Y j) (i : Fin q) (j : Fin b) :
    (productMeasurements G u).push j (u i j) = (productMeasurements G u).evaluation i j := rfl

end
end ZilberPink.DyadicOrbit

/-! ## Weights in the product model -/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action.Translates

variable {A : Action Γ E} (S : A.Translates) {b c : ℕ} {j : Fin b → ℕ}
    (G : AddSubgroup (∀ i, A.Wire c (j i)))

include S in
theorem finite_band (m : ℕ) : Finite (A.Band m) :=
  Finite.of_injective _ (S.band_bijective m).1

def productModel : A.WireMeasurements c j := by
  letI (i : Fin b) : Finite (A.Band (j i)) := S.finite_band _
  exact productMeasurements G (fun i k => A.wireRow c (j k) (S.g i))

theorem packets_productModel {m : ℕ} (hm : ∀ k, j k ≤ m) : S.Packets (S.productModel G) m := by
  refine ⟨hm,fun _ _ => Set.mem_univ _,fun i => ⟨S.g i,rfl,fun k => ?_⟩⟩
  rw [S.wire_transport c (hm k) (rfl : S.mark m (S.g i) = S.mark m (S.g i))]
  exact le_rfl

theorem productModel_weight {m d w : ℕ} (hm : ∀ k, j k ≤ m) {C length : ℝ}
    (h : SizeBounds (S.productModel G) d w C length) :
    length * w + h.indexTerm ≤ 4 * C * d * finrank R E :=
  (S.packets_productModel G hm).weight_add_index h

end Action.Translates

end
end ZilberPink.DyadicOrbit
