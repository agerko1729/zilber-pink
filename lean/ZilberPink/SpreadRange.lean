import ZilberPink.FaithfulSpread
import ZilberPink.AALArithmeticCurve

/-!
# Retaining an arithmetic range throughout a spread

The closure and deleted boundary of an invariant locally
closed image give invariant closed and open conditions
on the projective coordinates of the total space.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel Topology
noncomputable section

theorem ProjectiveModel.SameCoordinates.regular_of_comp
    {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {n d : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y n} {L : ProjectiveModel S d}
    {f : X → Y} (h : M.SameCoordinates N f) {g : S → X} (hg : L.RegularInCharts N (f ∘ g)) :
    L.RegularInCharts M g := by
  intro x
  obtain ⟨U,j,k,F,G,hU,hx,hy⟩ := hg x
  refine ⟨U,j,k,F,G,hU,hx,fun t ht => ?_⟩
  obtain ⟨hj,hk,hv⟩ := hy t ht
  refine ⟨hj,(h.chart_ne_iff _ _).mp hk,?_⟩
  rw [← h.chart_eq k (g t)]
  exact hv

namespace Spread

variable (A : ModelObj) (z : A.X)

theorem exists_data_in {R : Set A.ambient.X} (hr : IsLocallyClosed R)
    (hi : ∀ σ, MapsTo (A.ambient_stable.act σ) R R) (hsub : range A.intoAmbient ⊆ R) :
    ∃ D : Data A z, ∀ y ∈ D.U ∩ D.H, y.snd ∈ R := by
  obtain ⟨D⟩ := exists_data A z
  let G := A.ambient_stable
  let C := closure R
  let B := C \ R
  have hc (σ : ArithmeticAut) : MapsTo (G.act σ) C C := (hi σ).closure (G.act σ).continuous
  have hb (σ : ArithmeticAut) : MapsTo (G.act σ) B B :=
    fun _ h => ⟨hc σ h.1,G.mapsTo_compl hi σ h.2⟩
  let p : D.B.X → A.ambient.X := Product.snd
  have hp : Continuous p := (D.P.D.M.regular_snd A.ambient.M).continuous
  have he (σ : ArithmeticAut) (t : D.B.X) : p (D.stable.act σ t) = G.act σ (p t) :=
    congrArg Product.snd (D.P.D.M.act_segre A.ambient.M D.P.stable G σ t)
  have hpre {W : Set A.ambient.X} (h : ∀ σ, MapsTo (G.act σ) W W) (σ : ArithmeticAut) :
      MapsTo (D.stable.act σ) (p ⁻¹' W) (p ⁻¹' W) := by
    intro t ht
    change p (D.stable.act σ t) ∈ W
    rw [he]
    exact h _ ht
  let E : Data A z :=
    { D with
      H := D.H ∩ p ⁻¹' C
      U := D.U ∩ p ⁻¹' Bᶜ
      closedH := D.closedH.inter (isClosed_closure.preimage hp)
      openU := D.openU.inter (hr.isOpen_coborder.preimage hp)
      stableH := fun σ _ h => ⟨D.stableH σ h.1,hpre hc σ h.2⟩
      stableU := fun σ _ h => ⟨D.stableU σ h.1,hpre (G.mapsTo_compl hb) σ h.2⟩
      fiber := fun t => by
        constructor
        · exact fun h => (D.fiber _).mp ⟨h.1.1,h.2.1⟩
        intro h
        obtain ⟨hu,hc'⟩ := (D.fiber _).mpr h
        exact ⟨⟨hu,fun hh => hh.2 (hsub h)⟩,hc',subset_closure (hsub h)⟩ }
  exact ⟨E,fun _ hy => Classical.byContradiction (fun hh => hy.1.2 ⟨hy.2.2,hh⟩)⟩

variable {A z} {X : Type} [TopologicalSpace X] {M : ProjectiveModel X A.n}
    {g : X → A.ambient.X} {f : A.X → X}

theorem exists_data_over (h : M.SameCoordinates A.ambient.M g)
    (hs : M.StableOverAlgebraics) (hf : g ∘ f = A.intoAmbient) :
    ∃ D : Data A z, ∀ y ∈ D.U ∩ D.H, y.snd ∈ range g := by
  refine exists_data_in A z h.isLocallyClosed_range ?_ ?_
  · rintro σ _ ⟨x,rfl⟩
    exact ⟨hs.act σ x,h.act_eq hs A.ambient_stable σ x⟩
  rw [← hf]
  exact range_comp_subset_range _ _

theorem Data.exists_map (D : Data A z) (h : M.SameCoordinates A.ambient.M g)
    (hf : g ∘ f = A.intoAmbient) (he : ∀ y ∈ D.U ∩ D.H, y.snd ∈ range g) :
    ∃ k : D.S.obj.X → X, D.S.obj.M.RegularInCharts M k ∧ k ∘ D.incl = f := by
  have hh (y : D.S.obj.X) : D.pointed.ambient y ∈ range g :=
    he y.val ⟨y.property.1.1.1,D.Y_subset y.property.2⟩
  choose k hk using hh
  have hu : g ∘ k = D.pointed.ambient := funext hk
  exact ⟨k,h.regular_of_comp (hu.symm ▸ D.pointed.regular_ambient),funext fun x =>
    h.isEmbedding.injective ((hk (D.incl x)).trans (congrFun hf x).symm)⟩

end Spread
end
end ZilberPink.Coordinates
