import ZilberPink.PointExcessPower
import ZilberPink.ArithmeticGainLower

/-!
# Bounded arithmetic dimension gain on ordinary powers

A single coefficient tuple defines an input and all its
Cartesian powers. Its arithmetic envelope bounds the
additional dimensions in every arity.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj ProjectiveModel
noncomputable section
variable {B D : ModelObj} (hb : B.M.StableOverAlgebraics) (hd : D.M.StableOverAlgebraics)

theorem gain_fiber (b : D.X) (R : D.X → Set B.X) (hc : D.ClosedFamily B R)
    (he : ∀ σ d, hb.act σ '' R d = R (hd.act σ d))
    {Y : Subvariety B.X} (hy : R b = (Y : Set B.X)) :
    sdim (hb.envelope Y) - sdim Y ≤ sdim (hd.envelope (ZilberPink.point b)) := by
  let A := D.product B
  have ha : A.M.StableOverAlgebraics := D.M.stableOverAlgebraics_segre B.M hd hb
  have hf : A.M.RegularInCharts D.M Product.fst := D.M.regular_fst B.M
  have hg : A.M.RegularInCharts B.M Product.snd := D.M.regular_snd B.M
  have hfe (σ : ArithmeticAut) (x : A.X) : (ha.act σ x).fst = hd.act σ x.fst :=
    congrArg Product.fst (D.M.act_segre B.M hd hb σ x)
  have hge (σ : ArithmeticAut) (x : A.X) : (ha.act σ x).snd = hb.act σ x.snd :=
    congrArg Product.snd (D.M.act_segre B.M hd hb σ x)
  let T := {x : A.X | x.snd ∈ R x.fst}
  have hT : Chow.DefinedOverAlgebraics A.M.chow T := by
    apply ha.defined_of_mapsTo hc
    intro σ x hx
    change (ha.act σ x).snd ∈ R (ha.act σ x).fst
    rw [hge,hfe,←he]
    exact mem_image_of_mem _ hx
  let K := D.M.productVariety B.M (ZilberPink.point b) Y
  have h₁ : hf.imageClosure K = ZilberPink.point b := product_image_fst _ _
  have h₂ : hg.imageClosure K = Y := product_image_snd _ _
  have hsub : (ha.envelope K : Set A.X) ⊆ T := by
    apply A.M.arithmeticClosure_minimal hT
    rintro x ⟨hx,hxy⟩
    change x.snd ∈ R x.fst
    rw [show x.fst = b from hx,hy]
    exact hxy
  have ht := hf.dimension_gain_eq_of_fiber ha hd hfe K (by
    intro x hx hv
    rw [h₁] at hv
    have hx' := hsub hx
    change x.snd ∈ R x.fst at hx'
    rw [show x.fst = b from hv,hy] at hx'
    exact ⟨hv,hx'⟩)
  have hu := hg.dimension_gain_envelope ha hb hge K
  rw [h₁,D.point_dim,sub_zero] at ht
  rw [h₂,ht] at hu
  exact hu

theorem mem_power (Y : Subvariety B.X) (n : ℕ) (x : (origin.power B n).X) :
    x ∈ (PointExcess.power Y n : Set (origin.power B n).X) ↔ ∀ j, origin.slot B n j x ∈ (Y : Set B.X) := by
  induction n with
  | zero => exact ⟨fun _ j => j.elim0,fun _ => mem_univ _⟩
  | succ n ih =>
    constructor
    · intro hx j
      exact Fin.cases hx.2 (fun k => (ih x.fst).mp hx.1 k) j
    intro hx
    exact ⟨(ih x.fst).mpr (fun j => hx j.succ),hx 0⟩

theorem gain_power (Y : Subvariety B.X) :
    ∃ c : ℕ, ∀ n, sdim ((origin.power_stable B origin_stable hb n).envelope (PointExcess.power Y n)) -
      sdim (PointExcess.power Y n) ≤ (c:ℤ) := by
  obtain ⟨D,R,b,hd,hy,hc,he⟩ := B.exists_coefficient_family Y.isClosed
  refine ⟨(sdim (hd.envelope (ZilberPink.point b))).toNat,fun n => ?_⟩
  let A := origin.power B n
  let S : D.X → Set A.X := fun d => {x | ∀ j, origin.slot B n j x ∈ R d}
  have ha : A.M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  have hS : D.ClosedFamily A S := by
    let π (j : Fin n) (x : D.M.Product A.M) : D.M.Product B.M := ⟨x.fst,origin.slot B n j x.snd⟩
    have hπ (j : Fin n) : Continuous (π j) :=
      ((D.M.regular_fst A.M).segreMk ((origin.slot_regular B n j).comp (D.M.regular_snd A.M))).continuous
    have ht : {x : D.M.Product A.M | x.snd ∈ S x.fst} =
        ⋂ j, π j ⁻¹' {u | u.snd ∈ R u.fst} := by
      ext x
      rw [mem_iInter]
      rfl
    unfold ClosedFamily
    rw [ht]
    exact isClosed_iInter fun j => hc.preimage (hπ j)
  have hi (σ : ArithmeticAut) (d : D.X) : ha.act σ '' S d = S (hd.act σ d) := by
    ext t
    obtain ⟨x,rfl⟩ := (ha.act σ).surjective t
    rw [(ha.act σ).injective.mem_set_image]
    change (∀ j, origin.slot B n j x ∈ R d) ↔ ∀ j, origin.slot B n j (ha.act σ x) ∈ R (hd.act σ d)
    apply forall_congr'
    intro j
    rw [origin.slot_act B origin_stable hb n,←he hb,(hb.act σ).injective.mem_set_image]
  have hj : S b = (PointExcess.power Y n : Set A.X) := by
    ext x
    rw [mem_power]
    exact forall_congr' fun _ => by rw [hy]
  exact (gain_fiber ha hd b S hS hi hj).trans (by omega)

end
end ZilberPink.Coordinates.OwnEnvelope
