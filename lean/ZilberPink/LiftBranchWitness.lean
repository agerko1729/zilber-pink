import ZilberPink.LiftBranchPair
import ZilberPink.LocalBranchRegular

/-!
# A witness at an irregular point of a locally covered analytic image
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

theorem exists_badPair (L : EmbeddingChart u k) (hL : f x ∈ L.region)
    (hf : ContinuousAt f x) (ha : AnalyticAt ℂ (L.coord ∘ f) x) (hd : Full p (L.coord ∘ f) x)
    (hz : ∀ᶠ t in 𝓝 x, f t ∈ Z) (hZ : ComplexGerms.ZerosAt (L.coord '' (Z ∩ L.region)) (L.coord (f x)))
    (hr : ¬ Regular Z (f x) p)
    (W : ∀ j, (Vec j → DomainQuotient Γ D) → Vec j → Prop)
    (hw : ∀ j g y, W j g y → ContinuousAt g y)
    (hc : ∀ T : Set (DomainQuotient Γ D), (∀ j g y, W j g y → g y = f x → g ⁻¹' T ∈ 𝓝 y) → T ∈ 𝓝[Z] (f x)) :
    ∃ j g y, W j g y ∧ g y = f x ∧ BadPair p f x g y := by
  by_contra hn
  have hx := hz.self_of_nhds
  have hg (j) (g : Vec j → DomainQuotient Γ D) (y) (h : W j g y) (he : g y = f x) :
      CommonGraph p (L.coord ∘ f) x (L.coord ∘ g) y :=
    by_contra fun h' => hn ⟨j,g,y,h,he,u,k,L,hL,h'⟩
  have hex : ∃ j g y, W j g y ∧ g y = f x := by
    by_contra h
    exact mem_of_mem_nhdsWithin hx (hc ∅ (fun j g y h' he => (h ⟨j,g,y,h',he⟩).elim))
  obtain ⟨j,g,y,hw',he⟩ := hex
  obtain ⟨q,ψ,hq,hψ,h₁,_⟩ := hg j g y hw' he
  have hh : ∀ᶠ v in 𝓝[Z] (f x), L.coord v = ψ (q (L.coord v)) := by
    apply hc
    intro j g y h he
    have ht : ContinuousAt (L.coord ∘ g) y := (L.continuous _ (he.symm ▸ hL)).comp (hw j g y h)
    exact (hg j g y h he).transfers ha ht hd (congrArg L.coord he) hq hψ h₁
  let T := L.coord '' (Z ∩ L.region)
  have hu : ∀ᶠ t in 𝓝 (L.coord (f x)), t ∈ T → t = ψ (q t) := by
    have h := L.continuous_recover.mono (image_mono inter_subset_right) (L.coord (f x))
      (show L.coord (f x) ∈ T from ⟨_,⟨hx,hL⟩,rfl⟩)
    have ht : Tendsto L.recover (𝓝[T] (L.coord (f x))) (𝓝 (f x)) := by
      simpa only [L.left_inv _ hL] using h.tendsto
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hh),self_mem_nhdsWithin] with t h ht
    obtain ⟨hm,he⟩ := L.recover_spec ht
    simpa only [he] using h hm
  have ht : ∀ᶠ t in 𝓝 x, L.coord (f t) ∈ T := by
    filter_upwards [hz,hf.eventually (L.isOpen.mem_nhds hL)] with t ht ht'
    exact ⟨_,⟨ht,ht'⟩,rfl⟩
  exact hr ((L.regular_iff hL hx p).mpr (hd.regular ha hq hψ hZ ht hu))

end ZilberPink.Coordinates.DomainQuotient
