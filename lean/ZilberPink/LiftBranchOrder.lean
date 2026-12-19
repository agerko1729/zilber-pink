import ZilberPink.LiftBranchPair

/-!
# Intrinsic Jacobian order of a punctured chart into the period quotient
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

def BranchAnalytic (f : Vec d → DomainQuotient Γ D) (x : Vec d) : Prop :=
  ContinuousAt f x ∧ ∀ {u k} (L : EmbeddingChart u k), f x ∈ L.region → AnalyticAt ℂ (L.coord ∘ f) x

def BranchFull (p : ℕ) (f : Vec d → DomainQuotient Γ D) (x : Vec d) : Prop :=
  ∀ {u k} (L : EmbeddingChart u k), f x ∈ L.region → Full p (L.coord ∘ f) x

def BranchOrder (p m : ℕ) (f : Vec d → DomainQuotient Γ D) (x : Vec d) : Prop :=
  ∀ {u k} (L : EmbeddingChart u k), f x ∈ L.region → Thick p m (L.coord ∘ f) x

theorem branchOrder_iff (L : EmbeddingChart u k) (hx : f x ∈ L.region)
    (hf : ContinuousAt f x) (ha : AnalyticAt ℂ (L.coord ∘ f) x) (m : ℕ) :
    BranchOrder p m f x ↔ Thick p m (L.coord ∘ f) x := by
  refine ⟨fun h => h L hx,fun h _ _ T ht => ?_⟩
  obtain ⟨g,hg,he⟩ := L.factor_vec hx (T.holomorphic _ ht)
  exact (h.post hg ha).congr (hf.eventually he)

theorem BranchAnalytic.order_zero (h : BranchAnalytic f x) : BranchOrder p 0 f x :=
  fun L hx => thick_zero (h.2 L hx)

theorem BranchFull.finite_order (h : BranchFull p f x) (ha : BranchAnalytic f x)
    (L : EmbeddingChart u k) (hx : f x ∈ L.region) : ∃ m, ¬ BranchOrder p m f x := by
  obtain ⟨m,hm⟩ := (h L hx).finite_order (ha.2 L hx)
  exact ⟨m,fun hh => hm (hh L hx)⟩

theorem BranchAnalytic.zerosAt_order (ha : BranchAnalytic f x)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (L : EmbeddingChart u k) (hx : f x ∈ L.region) (m : ℕ) :
    ComplexGerms.ZerosAt {y | BranchOrder p m f y} x := by
  let F := L.coord ∘ f
  let h := fun v : Vec d × Vec d => F (v.1+v.2)
  have hF : AnalyticAt ℂ F x := ha.2 L hx
  have hh : AnalyticAt ℂ h (x,0) :=
    hF.comp_of_eq (analyticAt_fst.fun_add analyticAt_snd) (add_zero _)
  apply (thick_zerosAt hh p m).congr
  filter_upwards [ha.1.eventually (L.isOpen.mem_nhds hx),hF.eventually_analyticAt,hf] with y hy ha hf
  exact (thick_shift F y).trans (branchOrder_iff L hy hf ha m).symm

end ZilberPink.Coordinates.DomainQuotient
