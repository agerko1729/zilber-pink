import ZilberPink.ConstantRankLeaves
import ZilberPink.Geometric.Centers
import ZilberPink.ModelConjugation.Velocities

/-!
# Integrating prescribed directions in a fiber of constant rank
-/

namespace ZilberPink.ConstantRank
open Filter Module
open scoped Topology
noncomputable section
variable {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup T] [NormedSpace ℂ T] {f : E → F}

theorem prescribed_leaf (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f 0).toLinearMap.ker ≤
      finrank ℂ (fderiv ℂ f t).toLinearMap.ker)
    (R : T →L[ℂ] E) (hR : ∀ v, fderiv ℂ f 0 (R v) = 0) :
    ∃ b : T → E, b 0 = 0 ∧ AnalyticAt ℂ b 0 ∧ fderiv ℂ b 0 = R ∧
      ∀ᶠ t in 𝓝 0, f (b t) = f 0 := by
  have hr' : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f 0).toLinearMap.range := by
    filter_upwards [hr] with t ht
    have := (fderiv ℂ f t).toLinearMap.finrank_range_add_finrank_ker
    have := (fderiv ℂ f 0).toLinearMap.finrank_range_add_finrank_ker
    omega
  obtain ⟨P,K,L,G,_,hL,hl,hu,_,hG,_⟩ := product_chart hf hr'
  let W := fun t : T => (P (f 0),K (R t))
  have hw : AnalyticAt ℂ W 0 := analyticAt_const.prod ((K.comp R).analyticAt _)
  have hw₀ : W 0 = (P (f 0),K 0) := by simp [W]
  let b := L ∘ W
  have hb : AnalyticAt ℂ b 0 := hL.comp_of_eq hw hw₀
  have hb₀ : b 0 = 0 := by unfold b; rw [Function.comp_apply,hw₀];exact hl.self_of_nhds
  refine ⟨b,hb₀,hb,?_,?_⟩
  · let J := fun y : E => (P (f y),K y)
    have hJ := (P.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).prodMk K.hasFDerivAt
    have h := (hL.differentiableAt.hasFDerivAt.comp 0 hJ).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 0] L ∘ J from (show L ∘ J =ᶠ[𝓝 0] id from hl).symm)
    have he := h.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    have hW := (hasFDerivAt_const (P (f 0)) (0:T)).prodMk ((K.comp R).hasFDerivAt)
    have hd := ((show DifferentiableAt ℂ L (W 0) from hw₀.symm ▸ hL.differentiableAt).hasFDerivAt.comp 0 hW).fderiv
    rw [hw₀] at hd
    apply ContinuousLinearMap.ext
    intro v
    have ht := DFunLike.congr_fun he (R v)
    change fderiv ℂ L (P (f 0),K 0) (P (fderiv ℂ f 0 (R v)),K (R v)) = R v at ht
    rw [hR,map_zero P] at ht
    exact (DFunLike.congr_fun hd v).trans ht
  have ht : Tendsto W (𝓝 0) (𝓝 (P (f 0),K 0)) := hw₀ ▸ hw.continuousAt.tendsto
  have hb' : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb₀] using hb.continuousAt.tendsto
  filter_upwards [ht.eventually hu,hb'.eventually hG] with t h₁ h₂
  exact h₂.symm.trans ((congrArg G (congrArg Prod.fst h₁)).trans hG.self_of_nhds)

end
end ZilberPink.ConstantRank

/-!
## Conjugate horizontal germs with immersed projection

Pass to the Zariski closure of the source germ. On its conjugate,
work at a generic point of locally maximal differential rank. The
conjugated tangent directions integrate in the fiber through that point.
There is no assertion that the automorphism maps an analytic germ to
an analytic germ or respects the Betti marking.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter HorizontalDimension
open scoped Topology Matrix.Norms.Elementwise
open private max_open from ZilberPink.Geometric.Centers
noncomputable section
variable {B C : ModelObj} {σ : ℂ ≃+* ℂ} {n r d e l : ℕ}
  {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ} {M : B.X → Fin n → Mat r}
  {p : B.X → Vec l} {f : B.X → C.X}

private theorem injective_chart {g : Vec d → C.X} (hg : C.M.Plot g) (hi : Immersive g)
    {i : Fin C.n} (hj : C.M.rep (g 0) i ≠ 0) : Function.Injective (fderiv ℂ (C.M.chart i ∘ g) 0) := by
  obtain ⟨j,hn,hi⟩ := hi
  let b := C.M.chart i ∘ g
  let R := fun (x : Vec C.n) (k : Fin C.n) => x k / x j
  have hR : AnalyticAt ℂ R (b 0) := analyticAt_pi_iff.mpr fun k =>
    (analyticAt_pi_iff.mp analyticAt_id k).div (analyticAt_pi_iff.mp analyticAt_id j) (div_ne_zero hn hj)
  have he : R ∘ b =ᶠ[𝓝 0] C.M.chart j ∘ g :=
    (hg.eventually_of_near (C.M.near_of_isOpen (C.M.isOpen_chartDomain i) hj)).mono
      fun _ h => funext fun _ => div_div_div_cancel_right₀ h _ _
  intro v w hv
  apply hi
  rw [←he.fderiv_eq, fderiv_comp _ hR.differentiableAt (hg.analytic_chart hj).differentiableAt]
  exact congrArg (fderiv ℂ R (b 0)) hv

structure Leaf (U : B.X → B.X → Mat r) (p : B.X → Vec l) (f : B.X → C.X)
    (g : Vec d → B.X) : Prop where
  plot : B.M.Plot g
  immersed : Immersive (f ∘ g)
  horizontal : ∀ᶠ t in 𝓝 0, U (g 0) (g t) = 1
  param : ∀ᶠ t in 𝓝 0, p (g t) = p (g 0)

variable (hU : Pfaffian B U u M) (hp : ScalarVec B p) (hf : B.M.RegularInCharts C.M f)
  (A : Action B σ) (L : Action C σ) (h : Coefficients A u M p)
  (hs : ∀ x, f (A.e x) = L.e (f x)) {g : Vec d → B.X}

include hU hf in
private theorem Leaf.recenter (hg : Leaf (B := B) (C := C) U p f g) :
    ∀ᶠ s in 𝓝 0, Leaf (B := B) (C := C) U p f (fun t => g (s+t)) := by
  filter_upwards [hg.plot.eventually_plot,hg.immersed.recenter (hf.preservesPlots hg.plot),
    hU.recenter hg.plot hg.horizontal,hg.param.eventually_nhds] with s hh hi hu hp
  refine ⟨hh,hi,by simpa only [add_zero] using hu,?_⟩
  have hb : Tendsto (fun t : Vec d => s+t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const_add s).tendsto (0 : Vec d)
  filter_upwards [hb.eventually hp] with t ht
  exact ht.trans (by simpa only [add_zero] using hp.self_of_nhds.symm)

include hU hp hf h hs in
private theorem integrate (hg : Leaf (B := B) (C := C) U p f g)
    {k : Vec e → B.X} (hk : B.M.Plot k) (he : k 0 = A.e (g 0))
    {j : Fin B.n} (hj : B.M.rep (g 0) j ≠ 0)
    (hv : ∀ v, ∃ w, fderiv ℂ (B.M.chart j ∘ k) 0 w = σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v)
    (hr : ∀ᶠ t in 𝓝 0,
      Module.finrank ℂ (fderiv ℂ (fun z => (U (k 0) (k z),p (k z))) 0).toLinearMap.ker ≤
      Module.finrank ℂ (fderiv ℂ (fun z => (U (k 0) (k z),p (k z))) t).toLinearMap.ker) :
    ∃ b : Vec d → Vec e, b 0 = 0 ∧ Leaf (B := B) (C := C) U p f (k ∘ b) := by
  let F := fun t => (U (k 0) (k t),p (k t))
  have ha : AnalyticAt ℂ F 0 := (hU.equation k hk).1.prod (analyticAt_pi_iff.mpr fun i => (hp i).analytic hk)
  obtain ⟨i,hi,hi',hproj⟩ := map_velocity A L hf hs hg.plot hk he hj
  let G := C.M.chart i ∘ f ∘ k
  have hG : AnalyticAt ℂ G 0 := (hf.preservesPlots hk).analytic_chart hi'
  have hD := injective_chart (hf.preservesPlots hg.plot) hg.immersed hi
  obtain ⟨R,hR,hI⟩ := lift_directions σ _ (fderiv ℂ G 0) (fderiv ℂ F 0).toLinearMap.ker hD (by
    intro v
    obtain ⟨w,hw⟩ := hv v
    exact ⟨w,horizontal_velocity hU hp h hg.plot hk he hg.horizontal hg.param hj hw,hproj v w hw⟩)
  obtain ⟨b,hb₀,hb,hd,hb'⟩ := ConstantRank.prescribed_leaf ha hr R hR
  have hu : ∀ᶠ t in 𝓝 0, U (k 0) (k (b t)) = U (k 0) (k 0) :=
    hb'.mono fun _ ht => congrArg Prod.fst ht
  obtain ⟨hl,hu⟩ := (hU.subleaf hk).self_of_nhds b hb hb₀ hu
  have h₀ : (k ∘ b) 0 = k 0 := congrArg k hb₀
  refine ⟨b,hb₀,hl,⟨i,?_,?_⟩,?_,?_⟩
  · simpa only [Function.comp_apply,hb₀] using hi'
  · change Function.Injective (fderiv ℂ (G ∘ b) 0)
    rw [fderiv_comp _ (hb₀.symm ▸ hG.differentiableAt) hb.differentiableAt,hb₀,hd]
    exact hI
  · rw [h₀]
    exact hu
  · rw [h₀]
    exact hb'.mono fun _ ht => congrArg Prod.snd ht

include hU hp hf h hs in
/-- A new leaf of the same dimension meets any nonempty relative
Zariski open of the conjugate closure. -/
theorem conjugate_leaf (hg : Leaf (B := B) (C := C) U p f g) {Z : Subvariety B.X}
    (hz : Locus g Z) {O : Set B.X} (ho : IsOpen O) (hne : ((A.var Z : Set B.X) ∩ O).Nonempty) :
    ∃ k : Vec d → B.X, Leaf (B := B) (C := C) U p f k ∧
      ∀ᶠ t in 𝓝 0, k t ∈ (A.var Z : Set B.X) ∩ O := by
  let Y := A.var Z
  obtain ⟨j,E,hE,he,hv⟩ := generic_velocity Y
  obtain ⟨P,H,hH,hq⟩ := hU.patch_rank hp Y
  have hb (x) : H x ≤ (Order.height Y).toNat := by
    obtain ⟨Q,_,hQ⟩ := hq x
    have hh := hQ.self_of_nhds
    rw [Q.center] at hh
    omega
  obtain ⟨T,hT,⟨w,hw⟩,ht⟩ := max_open H hH _ hb
  obtain ⟨N,hN,hNT⟩ := P.piece.embedding.isInducing.isOpen_iff.mp hT
  let S := (O ∩ E) ∩ (P.U ∩ N)
  have hS : IsOpen S := (ho.inter hE).inter (P.isOpen.inter hN)
  obtain ⟨y,hy,hyS⟩ := Y.isIrreducible.2 _ _ (ho.inter hE) (P.isOpen.inter hN)
    (Y.isIrreducible.2 _ _ ho hE hne he)
    ⟨P.piece.val w,w.property.2,w.property.1,(show w ∈ P.piece.val ⁻¹' N from hNT.symm ▸ hw)⟩
  have hfre : ∃ᶠ t in 𝓝 0, A.e (g t) ∈ S := by
    intro hn
    have hh := hz.minimal _ (hS.preimage A.e.continuous).isClosed_compl hn
    obtain ⟨z,hz',rfl⟩ := hy
    exact hh hz' hyS
  obtain ⟨s,hs',hl,hz'⟩ := (hfre.and_eventually ((hg.recenter hU hf).and (hz.recenter hg.plot))).exists
  let g' := fun t => g (s+t)
  have hs₀ : A.e (g' 0) ∈ S := by simpa only [g',add_zero] using hs'
  have hL : ∀ᶠ t in 𝓝 0, A.e (g' t) ∈ (Y : Set B.X) :=
    hz'.lands.mono fun t h => (A.mem Z _).mpr h
  let x : P.piece.B.X := ⟨A.e (g' 0),hs₀.2.1,hL.self_of_nhds⟩
  have hxT : x ∈ T := hNT ▸ (show x ∈ P.piece.val ⁻¹' N from hs₀.2.2)
  obtain ⟨Q,_,hQ⟩ := hq x
  obtain ⟨hj,hv'⟩ := hv P x hs₀.1.2 Q A g' hl.plot rfl hL
  let k := P.piece.val ∘ Q.g
  have hk : k 0 = P.piece.val x := congrArg P.piece.val Q.center
  obtain ⟨b,hb₀,hr⟩ := integrate hU hp hf A L h hs hl (P.piece.regular.preservesPlots Q.plot)
    hk hj hv' (by
      change ∀ᶠ t in 𝓝 0, Module.finrank ℂ (fderiv ℂ (fun z => (U (k 0) (k z),p (k z))) 0).toLinearMap.ker ≤
        Module.finrank ℂ (fderiv ℂ (fun z => (U (k 0) (k z),p (k z))) t).toLinearMap.ker
      rw [hk]
      have h₀ := hQ.self_of_nhds
      rw [Q.center] at h₀
      filter_upwards [hQ] with t hh
      exact Nat.le_of_add_le_add_right (show _ + H x ≤ _ + H x from
        (h₀.trans hh.symm).le.trans (Nat.add_le_add_left (ht _ hxT (Q.g t)) _)))
  have ho' : (k ∘ b) 0 ∈ O := by rw [Function.comp_apply,hb₀,hk]; exact hs₀.1.1
  exact ⟨k ∘ b,hr,(hr.plot.eventually_of_near (B.M.near_of_isOpen ho ho')).mono
    fun t ht => ⟨(Q.g (b t)).property.2,ht⟩⟩

end
end ZilberPink.Coordinates.ModelConjugation
