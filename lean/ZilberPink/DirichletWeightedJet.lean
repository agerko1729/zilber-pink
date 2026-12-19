import ZilberPink.DirichletWeightedMixture

/-!
# Uniform control of every fixed derivative through matrix mixtures
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set
open scoped Topology ComplexOrder Matrix.Norms.Frobenius ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def parts : List E → (E → F) → E → F
  | [],f => f
  | v::l,f => parts l (D v f)

theorem parts_smooth (l : List E) {f : E → F} {x : E} (hf : Smooth f x) : Smooth (parts l f) x := by
  induction l generalizing f with
  | nil => exact hf
  | cons v l ih => exact ih (hf.D v)

theorem parts_congr (l : List E) {f g : E → F} {x : E} (he : f =ᶠ[𝓝 x] g) :
    parts l f =ᶠ[𝓝 x] parts l g := by
  induction l generalizing f g with
  | nil => exact he
  | cons v l ih =>
    exact ih ((eventually_eventually_nhds.mpr he).mono fun _ hy =>
      DFunLike.congr_fun (show f =ᶠ[𝓝 _] g from hy).fderiv_eq v)

def JetBound (S : Set (E → F)) (x : E) : Prop :=
  ∀ l : List E, ∃ K : Set F, IsCompact K ∧ ∀ f ∈ S, parts l f x ∈ K

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Set (E → Square ι)} {x : E} {f g : E → Square ι}

omit [DecidableEq ι] in
theorem parts_triangle (l : List E) (hf : Smooth f x) (hg : Smooth g x) (b : ℝ) :
    parts l (fun y => triangle (f y) (b • g y)) x =
      triangle (parts l f x) (b • parts l g x) := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    have hd : D v (fun y => triangle (f y) (b • g y)) =ᶠ[𝓝 x] fun y => triangle (D v f y) (b • D v g y) := by
      filter_upwards [hf.near,hg.near] with y hy hu
      exact DFunLike.congr_fun ((triangular ι).hasFDerivAt.comp y
        (hy.diff.hasFDerivAt.prodMk (hu.diff.hasFDerivAt.const_smul b))).fderiv v
    exact (parts_congr l hd).eq_of_nhds.trans (ih (hf.D v) (hg.D v))

omit [DecidableEq ι] in
theorem parts_liftJet (l : List E) (hf : Smooth f x) (b : ℝ) (v : E) :
    parts l (liftJet b v f) x = triangle (parts l f x) (b • parts (v::l) f x) :=
  parts_triangle l hf (hf.D v) b

omit [DecidableEq ι] in
theorem JetBound.lift (h : JetBound S x) (hs : ∀ f ∈ S, Smooth f x) (b : ℝ) (v : E) :
    JetBound (liftJet b v '' S) x := by
  intro l
  obtain ⟨A,hA,ha⟩ := h l
  obtain ⟨B,hB,hb⟩ := h (v::l)
  let T := fun p : Square ι × Square ι => triangle p.1 (b • p.2)
  have ht : Continuous T := (triangular ι).continuous.comp (continuous_fst.prodMk (continuous_snd.const_smul b))
  refine ⟨T '' (A ×ˢ B),(hA.prod hB).image ht,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨(_, _),⟨ha f hf,hb f hf⟩,(parts_liftJet l (hs f hf) b v).symm⟩

theorem JetBound.mixtures (h : JetBound S x) {b : ℝ} (hb : 0 < b)
    (hs : ∀ f ∈ S, Smooth f x ∧ Sector b (f x)) : JetBound {f | Mixture S x f} x := by
  intro l
  induction l generalizing ι b with
  | nil => exact ⟨_,compact_sector hb,fun f hf => (Mixture.bounds hf hb hs).2⟩
  | cons v l ih =>
    obtain ⟨K,hK,hk⟩ := h [v]
    obtain ⟨a,ha,hu⟩ := exists_block_sector (compact_sector hb) (fun _ hy => Sector.accretive hy hb) hK
    have ht : ∀ g ∈ liftJet a v '' S, Smooth g x ∧ Sector a (g x) := by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨liftJet_smooth (hs f hf).1 a v,hu _ (hs f hf).2 _ (hk f hf)⟩
    obtain ⟨L,hL,hl⟩ := ih (h.lift (fun f hf => (hs f hf).1) a v) ha ht
    let T := fun A : Square (ι ⊕ ι) => a⁻¹ • upper ι A
    refine ⟨T '' L,hL.image ((upper ι).continuous.const_smul _),fun f hf => ?_⟩
    have hf' : Mixture S x f := hf
    refine ⟨_,hl _ (hf'.lift hb hs a v),?_⟩
    simp only [T,parts_liftJet l (hf'.bounds hb hs).1,upper_triangle,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

end
end ZilberPink.Energy.Dirichlet.Weighted
