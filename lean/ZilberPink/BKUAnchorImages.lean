import ZilberPink.BKUAnchorSpread
import ZilberPink.BKUAnchorLift
import ZilberPink.BKUAnchorOrbit
import ZilberPink.SpreadRetraction

/-!
# Transport to a smooth piece of a nearby conjugate subvariety
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open AnchorSpread
variable (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
    (y : (AnchorSpread.piece B Y).B.X) {x : B.X} {u : Vec r}

/-- The same rational vector in the original marking has finite
monodromy orbit over the chosen conjugate piece. -/
def ConjugateOrbit (u : Vec r) (σ : ArithmeticAut) (t : B.X) : Prop :=
  let z := (AnchorSpread.piece B Y).val y
  let Q := AnchorSpread.piece B (subvarietyAction (hb.act σ) Y)
  ∃ (ht : t ∈ V.patch z) (b : Q.B.X), Q.val b = t ∧
    (V.pullback Q.regular).FiniteMonodromyOrbit b ((V.transition (V.covers t) ht).l.mulVec u)

private theorem exists_orbit_spread (ho : (V.pullback (AnchorSpread.piece B Y).regular).FiniteMonodromyOrbit y u) :
    let z := (AnchorSpread.piece B Y).val y
    ∃ (C : ModelObj) (hc : C.M.StableOverAlgebraics) (a : C.X) (k : C.X → B.X) (H : C.X → Prop),
      (∀ σ, k (hc.act σ a) = hb.act σ z) ∧ C.M.Near a H ∧
        ∀ σ, H (hc.act σ a) → V.ConjugateOrbit hb Y y u σ (hb.act σ z) := by
  let A := AnchorSpread.piece B Y
  obtain ⟨D,k,hk,he,ha,hj⟩ := exists_spread hb Y y
  have hz : k (D.incl y) = A.val y := congrFun he y
  have hu : ((V.pullback hk).pullback D.incl_regular).FiniteMonodromyOrbit y u := by
    rw [V.pullback_comp_eq hk D.incl_regular A.regular he]
    exact ho
  have hc (σ) : k (D.S.stable.act σ (D.incl y)) = hb.act σ (A.val y) := by rw [ha,hz]
  refine ⟨D.S.obj,D.S.stable,D.incl y,k,_,hc,D.near_finiteOrbit (V.pullback hk) hu,?_⟩
  rintro σ ⟨ht',hv⟩
  let Q := AnchorSpread.piece B (subvarietyAction (hb.act σ) Y)
  obtain ⟨j,b,hg,hQ,hp,hm,_⟩ := hj σ
  have hq : Q.val b = hb.act σ (A.val y) := (congrFun hQ b).symm.trans ((congrArg k hm).trans (hc σ))
  have hu' := hv Q.B j hg b hm (fun a => (hp a).trans ((hp b).symm.trans (congrArg D.p hm)))
  rw [V.pullback_comp_eq hk hg Q.regular hQ] at hu'
  change k _ ∈ V.patch (k (D.incl y)) at ht'
  change (V.pullback Q.regular).FiniteMonodromyOrbit b
    ((V.transition (V.covers (k (D.S.stable.act σ (D.incl y)))) ht').l.mulVec u) at hu'
  clear hv
  revert hu' ht'
  rw [hc,hz]
  exact fun ht' hu' => ⟨ht',b,hq,hu'⟩

/-- The prescribed conjugate can include extra coordinates. -/
theorem near_conjugate_joint (ho : (V.pullback (AnchorSpread.piece B Y).regular).FiniteMonodromyOrbit y u)
    {A : ModelObj} (ha : A.M.StableOverAlgebraics) (a : A.X) :
    A.M.Near a (fun t => (∃ σ, ha.act σ a = t) → ∃ σ, ha.act σ a = t ∧
      V.ConjugateOrbit hb Y y u σ (hb.act σ ((AnchorSpread.piece B Y).val y))) := by
  obtain ⟨C,hc,s,_,_,_,hs,he⟩ := V.exists_orbit_spread hb Y y ho
  refine (lift_near hc ha a hs).mono ?_
  intro t ht h
  obtain ⟨σ,hσ,hu⟩ := ht h
  exact ⟨σ,hσ,he σ hu⟩

/-- There is a choice of conjugation realizing the prescribed image of
the mark, keeping a second point near its original location, and
preserving the finite orbit on the corresponding smooth piece. -/
theorem near_conjugate_orbit (ho : (V.pullback (AnchorSpread.piece B Y).regular).FiniteMonodromyOrbit y u)
    {H : B.X → Prop} (hx : B.M.Near x H) :
    let z := (AnchorSpread.piece B Y).val y
    B.M.Near z (fun t => (∃ σ, hb.act σ z = t) →
      ∃ (σ : ArithmeticAut) (ht : t ∈ V.patch z),
        let Q := AnchorSpread.piece B (subvarietyAction (hb.act σ) Y)
        ∃ b : Q.B.X, hb.act σ z = t ∧ H (hb.act σ x) ∧ Q.val b = t ∧
          (V.pullback Q.regular).FiniteMonodromyOrbit b ((V.transition (V.covers t) ht).l.mulVec u)) := by
  let z := (AnchorSpread.piece B Y).val y
  obtain ⟨C,hc,s,k,_,he,hs,hm⟩ := V.exists_orbit_spread hb Y y ho
  have hu := lift_near hc hb z (hs.and (lift_near hb hc s hx))
  refine hu.mono ?_
  intro t ht h
  obtain ⟨τ,hτ,hk,hx'⟩ := ht h
  obtain ⟨σ,hσ,hx''⟩ := hx' ⟨τ,rfl⟩
  have hy : hb.act σ z = t := (he σ).symm.trans ((congrArg k hσ).trans ((he τ).trans hτ))
  have hr : V.ConjugateOrbit hb Y y u σ t := hy ▸ hm σ (hσ.symm ▸ hk)
  obtain ⟨hi,b,hb',ho'⟩ := hr
  exact ⟨σ,hi,b,hy,hx'',hb',ho'⟩

end Variation

end
end ZilberPink.Coordinates
