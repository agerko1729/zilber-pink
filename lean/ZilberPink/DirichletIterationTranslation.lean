import ZilberPink.DirichletIterationOps
import ZilberPink.DirichletIterationMean

/-!
# Uniform local bounds for all translated iterates
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Matrix Filter Set Hermitian Cut MeasureTheory Function
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
  {X : FlatCover F Ω} {ρ : F →* Mat r} {K : Set ℂ}
  (P : Packet X ρ K) (S : Sheet X) {Z : Set ℂ}

def Repeats : Prop := ∃ V : Set ℂ, IsCompact V ∧ ∀ t : ℂ, ∃ u ∈ V, ∀ᶠ y in 𝓝 (0:ℂ),
    (P.metric (y+t)).value = (P.metric (y+u)).value

theorem repeats_of_outside {V : Set ℂ} (hc : IsCompact V) (p : Ω → Mat r)
    (h : ∀ t ∉ V, (P.metric t).value = p) : P.Repeats := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, z ∉ V := by
    by_contra! he
    exact noncompact_univ ℂ (eq_univ_of_forall he ▸ hc)
  have hu (t : ℂ) (ht : t ∉ V) : ∀ᶠ y in 𝓝 (0:ℂ), (P.metric (y+t)).value = p := by
    have hv : Tendsto (fun y : ℂ => y+t) (𝓝 0) (𝓝 t) := by
      simpa only [zero_add,id_eq] using (continuous_id.add_const t).tendsto 0
    exact (hv.eventually (hc.isClosed.isOpen_compl.eventually_mem ht)).mono fun _ hy => h _ hy
  refine ⟨insert z V,hc.insert _,fun t => ?_⟩
  by_cases ht : t ∈ V
  · exact ⟨t,mem_insert_of_mem _ ht,.of_forall fun _ => rfl⟩
  exact ⟨z,mem_insert _ _,((hu t ht).and (hu z hz)).mono fun _ h' => h'.1.trans h'.2.symm⟩

def center (t z : ℂ) (p : Point) := P.field S (p+(t,z))

def seeds (Z : Set ℂ) := {f : Point → Mat r | ∃ t : ℂ, ∃ z ∈ Z, f = P.center S t z}

theorem seeds_bound (hp : P.Repeats) (hk : IsCompact Z) (hK : Z ⊆ K) (hS : Z ⊆ S.region) :
    JetBound (P.seeds S Z) 0 ∧ ∃ b : ℝ, 0 < b ∧ ∀ f ∈ P.seeds S Z, Smooth f 0 ∧ Sector b (f 0) := by
  obtain ⟨V,hV,hv⟩ := hp
  have hF : ∀ p ∈ V ×ˢ Z, Smooth (P.field S) p :=
    fun p hx => (P.smooth _ S _ (hK hx.2) (hS hx.2)).smooth
  have hb := BoundedJets.compact (hV.prod hk) hF
  have he (f : Point → Mat r) (hf : f ∈ P.seeds S Z) :
      ∃ p ∈ V ×ˢ Z, f =ᶠ[𝓝 0] fun y => P.field S (y+p) := by
    obtain ⟨t,z,hz,rfl⟩ := hf
    obtain ⟨u,hu,he⟩ := hv t
    refine ⟨(u,z),⟨hu,hz⟩,?_⟩
    filter_upwards [(continuous_fst.tendsto (0:Point)).eventually he] with y hy
    exact congrFun hy (S.lift (y.2+z))
  constructor
  · intro l
    obtain ⟨T,hT,ht⟩ := hb.bounded l
    refine ⟨T,hT,fun f hf => ?_⟩
    obtain ⟨p,hp,hy⟩ := he f hf
    exact (parts_congr l hy).eq_of_nhds.symm ▸ ht ⟨p,hp⟩
  let A := P.field S '' (V ×ˢ Z)
  have ha : IsCompact A := (hV.prod hk).image_of_continuousOn fun p hp => (hF p hp).at.continuousAt.continuousWithinAt
  have hA : ∀ m ∈ A, Accretive m := by
    rintro _ ⟨p,_,rfl⟩
    exact accretive_of_posDef ((P.metric p.1).pos _)
  obtain ⟨b,hb0,hb'⟩ := exists_uniform_sector ha (F := Prod.snd) continuous_snd hA
  refine ⟨b,hb0,fun f hf => ?_⟩
  obtain ⟨p,hp,hy⟩ := he f hf
  refine ⟨((eventually_eventually_nhds.mpr hy).and (hb.smooth ⟨p,hp⟩)).mono fun _ h =>
    h.2.congr_of_eventuallyEq h.1,?_⟩
  rw [hy.eq_of_nhds,zero_add]
  exact hb' _ (mem_image_of_mem _ hp)

theorem iterate_mix {c : ℂ} {s : ℝ} (hs : Small c s) (n : ℕ) (t : ℂ) {z : ℂ} (hz : z ∈ Z) :
    Mixture (P.seeds S Z) 0 ((P.iterate hs n).center S t z) := by
  induction n generalizing t with
  | zero => exact .seed _ ⟨t,z,hz,rfl⟩
  | succ n ih =>
    refine (Mixture.mean hs (fun i => ih (t+s • direction i))).congr (.of_forall fun x => ?_)
    change mean c s _ = mean c s _
    apply congrArg
    funext i
    change ((P.iterate hs n).metric ((x.1+t)+s • direction i)).value _ =
      ((P.iterate hs n).metric (x.1+(t+s • direction i))).value _
    rw [add_assoc]; rfl

theorem uniform_centers (hp : P.Repeats) (hk : IsCompact Z) (hK : Z ⊆ K) (hS : Z ⊆ S.region) (c : ℂ) :
    let H := fun i : {s // Small c s} × ℕ × ℂ × Z => (P.iterate i.1.property i.2.1).center S i.2.2.1 i.2.2.2
    BoundedJets H 0 ∧ ∃ b : ℝ, 0 < b ∧ ∀ i, Sector b (H i 0) := by
  obtain ⟨h,b,hb,he⟩ := P.seeds_bound S hp hk hK hS
  have hm (i : {s // Small c s} × ℕ × ℂ × Z) := P.iterate_mix S i.1.property i.2.1 i.2.2.1 i.2.2.2.property
  refine ⟨⟨fun i => ((hm i).bounds hb he).1,fun l => ?_⟩,b,hb,fun i => ((hm i).bounds hb he).2⟩
  obtain ⟨D,hD,hd⟩ := h.mixtures hb he l
  exact ⟨D,hD,fun i => hd _ (hm i)⟩

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet
