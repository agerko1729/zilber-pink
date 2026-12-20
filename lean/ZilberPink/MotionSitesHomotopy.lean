import ZilberPink.FirstMonodromyPreserve
import ZilberPink.ScottMotionMeridian
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Changes of ordinary point preserving every return character
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

structure MarkSlide (e : Change ⟨P,x⟩ ⟨P,y⟩) : Prop where
  slide : MeridianOrbit.Slide e
  fixes : ∀ t ∈ P, e.map t = t
  trace : ∀ {r} {A : ℂ → Mat r} (ha : AnalyticOnNhd ℂ A (punctured P)) (g : FundamentalGroup (punctured P) x),
    (returnRep ha y (L:=1) (by simp) (e.loops g)).trace = (returnRep ha x (L:=1) (by simp) g).trace

theorem MarkSlide.refl (x : punctured P) : MarkSlide (Change.refl ⟨P,x⟩) :=
  ⟨MeridianOrbit.slide_refl _,fun _ _ => rfl,fun _ _ => by rw [Change.loops_refl];rfl⟩

theorem MarkSlide.trans (he : MarkSlide e) (hf : MarkSlide f) : MarkSlide (e.trans f) := by
  refine ⟨he.slide.trans hf.slide,fun t ht => (congrArg f.map (he.fixes t ht)).trans (hf.fixes t ht),?_⟩
  intro r A ha g
  rw [Change.loops_trans,MulEquiv.trans_apply,hf.trace,he.trace]

theorem MarkSlide.symm (he : MarkSlide e) : MarkSlide e.symm := by
  refine ⟨he.slide.symm,fun t ht => e.map.injective ((e.map.apply_symm_apply t).trans (he.fixes t ht).symm),?_⟩
  intro r A ha g
  rw [← he.trace ha (e.symm.loops g),Change.loops_symm,MulEquiv.apply_symm_apply]

open Path.Homotopic.Quotient in
private theorem around {X : Type} [TopologicalSpace X] (p q : C(X,X)) (h : p.Homotopy q)
    {u : X} (γ : Path u u) : (γ.map p.continuous).Homotopic
      (((h.evalAt u).trans (γ.map q.continuous)).trans (h.evalAt u).symm) := by
  have he := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt h γ)
  apply Path.Homotopic.Quotient.eq.mp
  change (mk (γ.map p.continuous)).trans (mk (h.evalAt u)) =
    (mk (h.evalAt u)).trans (mk (γ.map q.continuous)) at he
  change mk (γ.map p.continuous) = ((mk (h.evalAt u)).trans (mk (γ.map q.continuous))).trans (mk (h.evalAt u)).symm
  rw [← he,trans_assoc,trans_symm,trans_refl]

theorem markSlide_of_homotopy (hs : MeridianOrbit.Slide e) (hp : ∀ t ∈ P, e.map t = t)
    (h : (ContinuousMap.id (punctured P)).Homotopy ⟨e.restrict,e.restrict.continuous⟩) : MarkSlide e := by
  refine ⟨hs,hp,?_⟩
  intro r A ha g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  rw [←hγ,Change.loops_apply,returnRep_loop,returnRep_loop]
  let δ := γ.map e.restrict.continuous
  have hd : returnMatrix A (e.onPath γ) 1 = returnMatrix A δ 1 :=
    congrFun (framedReturn_eq_of_path (γ:=e.onPath γ) (η:=δ) (fun _ => rfl)
      (fun t : ℂ × ℂ => A t.2) (fun _ => 1)) 0
  have he : γ.Homotopic (((h.evalAt x).trans δ).trans (h.evalAt x).symm) := by
    have hh := around _ _ h γ
    rwa [show γ.map (ContinuousMap.id (punctured P)).continuous = γ by ext; rfl] at hh
  rw [hd,returnMatrix_homotopic ha he]
  obtain ⟨T,hT,hT'⟩ := MeridianLimit.similar_around ha (L:=1) (by simp) (h.evalAt x) δ
  exact Scott.trace_eq_of_similar ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT)) hT'

end
end ZilberPink.ScottMotion
