import ZilberPink.RelativePuncturesTransfer
import ZilberPink.AABFiber
import Mathlib.Topology.Homotopy.Product

/-!
# A monic hypersurface complement over an open parameter set
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Set Path.Homotopic.Quotient

noncomputable section

variable {d k : ℕ} (U : Set (Vec d)) (f : Polynomial (Poly (d+k)))

theorem continuous_left : Continuous (HodgeSum.left : Vec (d+k) → Vec d) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd k i)

theorem continuous_right : Continuous (HodgeSum.right : Vec (d+k) → Vec k) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd d i)

theorem append_left_right (x : Vec (d+k)) :
    Fin.append (HodgeSum.left x) (HodgeSum.right x) = x :=
  HodgeSum.ext_vec (HodgeSum.left_append _ _) (HodgeSum.right_append _ _)

def base (k : ℕ) : Set (Vec (d+k)) := HodgeSum.left ⁻¹' U

def baseProj : C(base U k,U) :=
  ⟨fun x => ⟨HodgeSum.left x.val,x.property⟩,(continuous_left.comp continuous_subtype_val).subtype_mk _⟩

def basePair : C(U × Vec k,base U k) :=
  ⟨fun x => ⟨Fin.append x.1.val x.2,(congrArg (· ∈ U) (HodgeSum.left_append x.1.val x.2)).mpr x.1.property⟩,
    ((Fin.continuous_append d k).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

theorem base_null {x : base U k} (β : Path x x)
    (h : mk (β.map (baseProj U).continuous) = refl (baseProj U x)) : mk β = refl x := by
  let b : C(base U k,Vec k) := ⟨fun y => HodgeSum.right y.val,continuous_right.comp continuous_subtype_val⟩
  let a := (β.map (baseProj U).continuous).prod (β.map b.continuous)
  have ha : mk a = refl (baseProj U x,b x) := by
    unfold a
    rw [← Path.Homotopic.prod_lift,h,show mk (β.map b.continuous) = refl (b x) from Subsingleton.elim _ _]
    rfl
  have he (y : base U k) : y = basePair U (baseProj U y,b y) := Subtype.ext (append_left_right _).symm
  have hh := ((Quotient.exact ha).map (basePair U)).pathCast (he x) (he x)
  have hp : (a.map (basePair U).continuous).cast (he x) (he x) = β := by
    apply Path.ext
    funext t
    exact (he (β t)).symm
  have hq : ((Path.refl (baseProj U x,b x)).map (basePair U).continuous).cast (he x) (he x) = Path.refl x := by
    apply Path.ext
    funext t
    exact (he x).symm
  rw [hp,hq] at hh
  exact Quotient.sound hh

def tube : Set (Vec ((d+k)+1)) := (Fin.tail ⁻¹' base U k) ∩ region f

theorem open_tube (hU : IsOpen U) : IsOpen (tube U f) :=
  ((hU.preimage continuous_left).preimage (continuous_pi fun i => continuous_apply i.succ)).inter (open_region f)

def tubeBase : C(tube U f,base U k) :=
  ⟨fun y => ⟨Fin.tail y.val,y.property.1⟩,
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val).subtype_mk _⟩

def tubeProj : C(tube U f,U) := (baseProj U).comp (tubeBase U f)

variable {f} (hm : f.Monic)

def tubeSection : C(base U k,tube U f) :=
  ⟨fun x => ⟨(atSection hm x.val).val,x.property,(atSection hm x.val).property⟩,
    (continuous_subtype_val.comp ((atSection hm).continuous.comp continuous_subtype_val)).subtype_mk _⟩

def tubeFiber (x : base U k) : C(punctured (roots f x.val),tube U f) :=
  ⟨fun z => ⟨(atFiber hm x.val z).val,x.property,(atFiber hm x.val z).property⟩,
    (continuous_subtype_val.comp (atFiber hm x.val).continuous).subtype_mk _⟩

end

end ZilberPink.PathCover.PolynomialOpen
