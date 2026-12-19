import ZilberPink.AffineLoopStrata
import ZilberPink.PeriodRationalImageTest
import ZilberPink.ParameterAffineModel

/-!
# Smooth images covering a constructible set of complex tuples
-/

namespace ZilberPink.AffineTest

open Coordinates Set Function Energy.Characters.Equation
noncomputable section

variable {n : ℕ}

private theorem test_preimage_closed {U : Set (Ambient.Space (n+1))} (hu : IsClosed U) :
    Test (Ambient.embed ⁻¹' U) := by
  obtain ⟨D,hD,h⟩ := ((Ambient.model (n+1)).closed_iff U).mp hu
  let g := fun x : Vec n => (Fin.cons 1 x : Vec (n+1))
  have he : Ambient.embed ⁻¹' U = g ⁻¹' D := by
    rw [h]
    ext x
    change (Ambient.model (n+1)).rep (Ambient.embed x) ∈ D ↔ g x ∈ D
    obtain ⟨c,hc,he⟩ := Ambient.rep_ofVector (g x) (by
      intro hh
      exact one_ne_zero (congrFun hh 0))
    change (Ambient.model (n+1)).rep (Ambient.embed x) = c • g x at he
    rw [he]
    exact hD.nonzero_smul_iff _ hc
  rw [he]
  exact hD.test.preimage (Fin.cases (Expression.const 1) (fun i => Expression.proj i))

theorem test_preimage_locallyClosed {U : Set (Ambient.Space (n+1))} (hu : IsLocallyClosed U) :
    Test (Ambient.embed ⁻¹' U) := by
  obtain ⟨V,W,hv,hw,rfl⟩ := hu
  have h := (test_preimage_closed hv.isClosed_compl).compl
  simp only [preimage_compl,compl_compl] at h
  exact h.inter (test_preimage_closed hw)

private theorem Test.smooth_cover {S : Set (Vec n)} (h : Test S) :
    ∃ R : Set (Set (Ambient.target n).X), R.Finite ∧
      (∀ T ∈ R, (Ambient.target n).SmoothImage T) ∧ ⋃₀ R = Ambient.embed '' S := by
  obtain ⟨F,hF⟩ := h.basic
  let U := fun c : F => (Principal.test c.val.f)ᶜ
  let C := fun c : F => ⋂ i, Principal.test (c.val.g i)
  obtain ⟨R,hr,hc,he⟩ := (Ambient.target n).smooth_images U C
    (fun _ => (Principal.closed_test _).isOpen_compl)
    (fun _ => isClosed_iInter fun _ => Principal.closed_test _)
  refine ⟨R,hr,hc,he.trans ?_⟩
  let M := Ambient.model (n+1)
  ext y
  constructor
  · intro hy
    obtain ⟨c,hu,hc⟩ := mem_iUnion.mp hy
    have hj : M.rep y 0 ≠ 0 := fun h => hu fun h' => (h' h).elim
    let x := Fin.tail (M.chart 0 y)
    have hx : x ∈ S := (hF _).mpr
      ⟨_,c.property,fun i => mem_iInter.mp hc i hj,fun h => hu fun _ => h⟩
    refine ⟨x,hx,M.eq_of_chart_eq (Ambient.chart_embed x).1 hj ?_⟩
    rw [(Ambient.chart_embed x).2]
    have h0 : M.chart 0 y 0 = 1 := div_self hj
    exact h0 ▸ Fin.cons_self_tail (M.chart 0 y)
  rintro ⟨x,hx,rfl⟩
  obtain ⟨c,hc,ha,hb⟩ := (hF x).mp hx
  have he (p : PrimeChart.Pol n) : Ambient.embed x ∈ Principal.test p ↔ MvPolynomial.eval x p = 0 := by
    change (M.rep _ _ ≠ 0 → _) ↔ _
    simp only [(Ambient.chart_embed x).2,Fin.tail_cons]
    exact ⟨fun h => h (Ambient.chart_embed x).1,fun h _ => h⟩
  exact mem_iUnion.mpr ⟨⟨c,hc⟩,mt (he _).mp hb,mem_iInter.mpr fun i => (he _).mpr (ha i)⟩

theorem Test.smooth_pieces {S : Set (Vec n)} (h : Test S) :
    ∃ (ι : Type) (_ : Finite ι) (B : ι → ModelObj) (f : ∀ i, (B i).X → Vec n),
      (∀ i, (B i).M.RegularInCharts (Ambient.model (n+1)) (Ambient.embed ∘ f i)) ∧
      (∀ i, Continuous (f i ∘ (B i).M.value)) ∧
      (∀ i, Test (range (f i))) ∧ S = ⋃ i, range (f i) := by
  obtain ⟨R,hR,hS,he⟩ := h.smooth_cover
  choose B g hg hg' using fun i : R => (hS _ i.property).2
  let M := Ambient.model (n+1)
  have hmem (i : R) (x : (B i).X) : g i x ∈ Ambient.embed '' S := by
    rw [← he]
    exact mem_sUnion.mpr ⟨_,i.property,hg' i ▸ mem_range_self _⟩
  let f := fun (i : R) (x : (B i).X) => Fin.tail (M.chart 0 (g i x))
  have hf (i : R) : Ambient.embed ∘ f i = g i := by
    funext x
    obtain ⟨v,_,hv⟩ := hmem i x
    change Ambient.embed (Fin.tail (M.chart 0 (g i x))) = _
    rw [← hv,(Ambient.chart_embed v).2,Fin.tail_cons]
  have hr (i : R) : range (f i) = Ambient.embed ⁻¹' i.val := by
    rw [← hg',← hf]
    ext x
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩,by rintro ⟨t,ht⟩; exact ⟨t,Ambient.embed_injective ht⟩⟩
  refine ⟨R,hR.to_subtype,B,f,fun i => (hf i).symm ▸ hg i,?_,
    fun i => (hr i).symm ▸ test_preimage_locallyClosed (hS _ i.property).1,?_⟩
  · intro i
    have hc : Continuous (fun v : (B i).M.Points => M.chart 0 (g i ((B i).M.value v))) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hj : M.rep (g i ((B i).M.value x)) 0 ≠ 0 := by
        rw [← hf]
        exact (Ambient.chart_embed _).1
      have ht : ContinuousAt (M.chart 0 ∘ M.value) ((hg i).onPoints x) := M.continuousAt_chart hj
      exact ht.comp (hg i).onPoints.continuous.continuousAt
    exact continuous_pi fun j => (continuous_apply j.succ).comp hc
  simp_rw [hr]
  rw [← preimage_iUnion]
  have hR' : (⋃ i : R, i.val) = Ambient.embed '' S := (show ⋃₀ R = ⋃ i : R, i.val from sUnion_eq_iUnion).symm.trans he
  exact ((congrArg (fun A => Ambient.embed ⁻¹' A) hR').trans
    (preimage_image_eq _ Ambient.embed_injective)).symm

end
end ZilberPink.AffineTest
