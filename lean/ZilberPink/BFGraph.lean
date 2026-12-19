import ZilberPink.PGAmbientGraph
import ZilberPink.SPPowerArithmetic

/-!
# Simultaneous regular maps into a Segre power

With identity parameter this is a closed graph. Equivariance
of the parameter and slot maps implies equivariance of the
entire tuple.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Topology ProjectiveModel

variable (S D B : ModelObj)

/-- Assemble the parameter and the ordered slots. -/
noncomputable def powerMap (g : S.X → D.X) :
    {i : ℕ} → (Fin i → S.X → B.X) → S.X → (D.power B i).X
  | 0, _, x => g x
  | _ + 1, f, x => Product.mk (powerMap g (Fin.tail f) x) (f 0 x)

variable {i : ℕ} (g : S.X → D.X) (f : Fin i → S.X → B.X)

@[simp] theorem param_powerMap (x : S.X) : D.param B i (S.powerMap D B g f x) = g x := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih (Fin.tail f)

@[simp] theorem slot_powerMap (j : Fin i) (x : S.X) : D.slot B i j (S.powerMap D B g f x) = f j x := by
  induction i with
  | zero => exact j.elim0
  | succ i ih => exact Fin.cases rfl (fun k => ih (Fin.tail f) k) j

theorem power_ext {x y : (D.power B i).X} (h : D.param B i x = D.param B i y)
    (he : ∀ j, D.slot B i j x = D.slot B i j y) : x = y := by
  apply D.pack_injective B i
  apply Prod.ext h
  rw [pack_slots, pack_slots, funext he]

variable {g f}

theorem regular_powerMap (hg : S.M.RegularInCharts D.M g) (hf : ∀ j, S.M.RegularInCharts B.M (f j)) :
    S.M.RegularInCharts (D.power B i).M (S.powerMap D B g f) := by
  induction i with
  | zero => exact hg
  | succ i ih => exact (ih (f := Fin.tail f) (fun k => hf k.succ)).segreMk (hf 0)

theorem pullback_joint_powerMap {w : ℤ} (W : WeightedVariation B.M w)
    (hg : S.M.RegularInCharts D.M g) (hf : ∀ j, S.M.RegularInCharts B.M (f j)) :
    WeightedVariation.pullback (S.regular_powerMap D B hg hf) (D.joint B W i) =
      WeightedVariation.sum (List.ofFn (fun j => WeightedVariation.pullback (hf j) W)) := by
  rw [joint, WeightedVariation.pullback_sum, slotList, List.map_map, List.ofFn_eq_map]
  apply congrArg WeightedVariation.sum
  exact List.map_congr_left fun j _ => WeightedVariation.pullback_eq_of_comp
    (S.regular_powerMap D B hg hf) (D.slot_regular B i j) (hf j) W
    (funext (S.slot_powerMap D B g f j))

theorem isClosedEmbedding_powerMap_id (hf : ∀ j, S.M.RegularInCharts B.M (f j)) :
    IsClosedEmbedding (S.powerMap S B id f) := by
  let u := S.powerMap S B id f
  have he : S.param B i ∘ u = id := funext (S.param_powerMap S B id f)
  have h : IsEmbedding u := IsEmbedding.of_comp (S.regular_powerMap S B S.M.regular_id hf).continuous
    (S.param_regular B i).continuous (he.symm ▸ IsEmbedding.id)
  refine ⟨h, ?_⟩
  have hr : range u = {y | u (S.param B i y) = y} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact congrArg u (congrFun he x),
      fun hy => ⟨_, hy⟩⟩
  change IsClosed (range u)
  rw [hr]
  exact ((S.regular_powerMap S B S.M.regular_id hf).comp (S.param_regular B i)).isClosed_equalizer
    (S.power B i).M.regular_id

theorem powerMap_act (hS : S.M.StableOverAlgebraics) (hD : D.M.StableOverAlgebraics)
    (hB : B.M.StableOverAlgebraics) (σ : ArithmeticAut)
    (hg : ∀ x, g (hS.act σ x) = hD.act σ (g x))
    (hf : ∀ j x, f j (hS.act σ x) = hB.act σ (f j x)) (x : S.X) :
    S.powerMap D B g f (hS.act σ x) = (D.power_stable B hD hB i).act σ (S.powerMap D B g f x) := by
  apply D.power_ext B
  · rw [param_powerMap, D.param_act B hD hB, param_powerMap, hg]
  intro j
  rw [slot_powerMap, D.slot_act B hD hB, slot_powerMap, hf]

end ZilberPink.Coordinates.ModelObj
