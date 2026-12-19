import ZilberPink.AABVertical
import ZilberPink.AABDense

/-!
# A punctured fiber surjects on the fundamental group

First represent any class in the open with local root
branches. Then move the class into the vertical line.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Set Function Path.Homotopic.Quotient

variable {n : ℕ} {f : Polynomial (Poly n)} (hm : f.Monic) {x : Vec n}

theorem fiber_surjective (hx : x ∈ good f) :
    Surjective (FundamentalGroup.map (atFiber hm x) (fiberPoint hm x)) := by
  have he : (atSection hm x).val ∈ overGood f := hx
  let z : {t : region f // t.val ∈ overGood f} := ⟨atSection hm x,he⟩
  have h := generic_surjective (open_region f) isOpen_overGood (fun y _ => generic_overGood hm y) z
  intro a
  obtain ⟨b,hb⟩ := h a
  obtain ⟨γ,hγ⟩ := mk_surjective b.toPath
  have hg : FundamentalGroup.fromPath (mk γ) = b := hγ
  rw [← hg] at hb
  let δ : Path (atSection hm x) (atSection hm x) := γ.map continuous_subtype_val
  change FundamentalGroup.fromPath (mk δ) = a at hb
  obtain ⟨α,hα⟩ := class_vertical hm x δ (fun t => (γ t).property)
  exact ⟨FundamentalGroup.fromPath (mk α),hα.trans hb⟩

end ZilberPink.PathCover.PolynomialOpen
