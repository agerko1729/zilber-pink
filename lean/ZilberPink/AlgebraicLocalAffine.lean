import ZilberPink.AlgebraicLocalTransverse
import ZilberPink.AlgebraicLocalProjection
import ZilberPink.RegularSheetDimension
import ZilberPink.PointPathLift

/-!
# Regularity on an affine prime locus

Simple fibers of a finite normalization give regular germs of the
Krull dimension arbitrarily near every complex point.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}

open ComplexGerms Filter Set
open scoped Topology

variable {d : ℕ} (P : Spec n) {x : Vec n} (hx : x ∈ locus P)

private theorem regular_of_graph {f : Vec n → Vec d} {g : Vec d → Vec n}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) (he : g (f x) = x)
    (hl : ∀ᶠ t in 𝓝 (f x), g t ∈ locus P ∧ f (g t) = t)
    (hr : ∀ᶠ y in 𝓝 x, y ∈ locus P → g (f y) = y) : RegularAt (locus P) x d := by
  let J := fun u : Vec d => f x + u
  have ha : AnalyticAt ℂ J 0 := analyticAt_const.add analyticAt_id
  have h₀ : J 0 = f x := add_zero _
  have ht : Tendsto J (𝓝 0) (𝓝 (f x)) := h₀ ▸ ha.continuousAt.tendsto
  refine ⟨g ∘ J,fun y => f y - f x,hg.comp_of_eq ha h₀,hf.sub analyticAt_const,
    (congrArg g h₀).trans he,?_,?_⟩
  · filter_upwards [ht.eventually hl] with t h
    exact ⟨h.1,by simp only [Function.comp_apply,h.2,J,add_sub_cancel_left]⟩
  simpa only [Function.comp_apply,J,add_sub_cancel] using hr

theorem frequently_regularAt (hd : ringKrullDim (Local P hx) = d) :
    ∃ᶠ y in 𝓝 x, y ∈ locus P ∧ RegularAt (locus P) y d := by
  obtain ⟨f,hi,hint⟩ := exists_normalization_of_dim P hx hd
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  let F := readTuple P (normCoords P d)
  choose p hp hs using fun i => exists_simple_test (d := d) (coords P i)
  have hnon : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  intro hn
  have hx' : character P hx ∘ coords P = x := funext (character_coords P hx)
  have hnear := (above_character P d hx).near_lift (coords P) (hx'.symm ▸ hn)
  obtain ⟨t,ht,c,hc,hneg⟩ := ((frequently_eval_ne hnon _).and_eventually hnear).exists
  let y := c ∘ coords P
  have hy := mem_locus_coords P c
  have hF : F y = t := hc.readTuple P d
  simp only [map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const] at ht
  obtain ⟨g,hg,hg₀,U,hU,he⟩ := exists_analytic_tuple (fun i => hc.root (coords P i))
    (fun i => hs i t _ (ht i) (hc.root _))
  have hl : ∀ᶠ v in 𝓝 t, g v ∈ locus P ∧ F (g v) = v := by
    filter_upwards [he,hc.near_lift (coords P) hU] with v hv h
    obtain ⟨e,hh,hu⟩ := h
    rw [← (hv _ hu).mp (fun i => hh.root _)]
    exact ⟨mem_locus_coords P e,hh.readTuple P d⟩
  have ha : AnalyticAt ℂ F y := analytic_readTuple _ _ _
  rw [← hF] at he hg hg₀ hl
  refine hneg ⟨hy,regular_of_graph P ha hg hg₀ hl ?_⟩
  filter_upwards [hU,ha.continuousAt.eventually he] with z hz he hz'
  symm
  apply (he z hz).mp
  intro i
  have h := (above_character P d hz').root (coords P i)
  rwa [character_coords] at h

private theorem affine_zeros (x : Vec n) : ZerosAt (locus P) x := by
  classical
  obtain ⟨F,hF⟩ : P.asIdeal.FG := IsNoetherian.noetherian _
  let g := fun p (w : Vec n) => MvPolynomial.eval w p
  refine ⟨F.image g,?_,Eventually.of_forall fun w => ?_⟩
  · rintro _ hf
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  simp only [Finset.forall_mem_image]
  let K := RingHom.ker (MvPolynomial.eval w)
  change P.asIdeal ≤ K ↔ (F : Set (MvPolynomial (Fin n) ℂ)) ⊆ K
  rw [← Ideal.span_le,hF]

theorem regularAt_of_regularLocalRing (hd : ringKrullDim (Local P hx) = d)
    (h : IsRegularLocalRing (Local P hx)) : RegularAt (locus P) x d := by
  obtain ⟨a,ha⟩ := (regular_iff_generators P hx hd).mp h
  obtain ⟨π,U,hU,hi⟩ := ha.exists_projection
  have hz : ZerosAt (locus P ∩ U) x := (affine_zeros P x).congr (by
    filter_upwards [hU] with y hy
    exact ⟨fun h => ⟨h,hy⟩,And.left⟩)
  have hm (V : Set (Vec n)) (hV : V ∈ 𝓝 x) : ∃ g : Vec d → Vec n,
      AnalyticAt ℂ g 0 ∧ Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ locus P ∩ U ∩ V := by
    obtain ⟨y,⟨_,g,q,hg,hq,hg₀,h₁,h₂⟩,hy⟩ := ((frequently_regularAt P hx hd).and_eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (inter_mem hU hV)))).exists
    have ht : Tendsto g (𝓝 0) (𝓝 y) := hg₀ ▸ hg.continuousAt.tendsto
    refine ⟨g,hg,(RegularAt.tangent_of_parametrization hg hq hg₀ (h₁.mono fun _ h => h.2) h₂).1,?_⟩
    filter_upwards [h₁,ht.eventually (mem_interior_iff_mem_nhds.mp hy)] with _ h h'
    exact ⟨⟨h.1,h'.1⟩,h'.2⟩
  obtain ⟨g,hg,hg₀,he⟩ := exists_section_of_injOn hz ⟨hx,mem_of_mem_nhds hU⟩ hi hm
  refine regular_of_graph P (π.analyticAt _) hg hg₀ (he.mono fun _ h => ⟨h.1.1,h.2⟩) ?_
  filter_upwards [hU,(π.continuous.tendsto x).eventually he] with _ hy he hy'
  exact hi he.1 ⟨hy',hy⟩ he.2

theorem regularAt_iff_regularLocalRing {k : ℕ} :
    RegularAt (locus P) x k ↔ IsRegularLocalRing (Local P hx) ∧ ringKrullDim (Local P hx) = k := by
  refine ⟨fun h => ?_,fun h => regularAt_of_regularLocalRing P hx h.2 h.1⟩
  have hb : Order.coheight P < ⊤ :=
    (le_add_self.trans (height_add_coheight_le P)).trans_lt (ENat.coe_lt_top n)
  have hd : ringKrullDim (Local P hx) = (Order.coheight P).toNat := by
    rw [local_krullDim,coord_krullDim]
    exact congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) (ENat.coe_toNat hb.ne).symm
  obtain ⟨y,⟨hy,hr⟩,he⟩ := ((frequently_regularAt P hx hd).and_eventually h.eventually_regularAt).exists
  rw [hr.dim_eq (he hy)] at hd
  exact ⟨regularLocalRing_of_regularAt P hx hd h,hd⟩

end
end ZilberPink.PrimeChart
