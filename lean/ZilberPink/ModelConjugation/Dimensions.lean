import ZilberPink.Geometric.Density
import ZilberPink.GlobalCounts.Criterion
import ZilberPink.ModelConjugation.Leaves
import ZilberPink.ModelConjugation.Models
import ZilberPink.ModelConjugation.Velocities

/-!
# Uniform fields for regular equations and incidence conditions

The chosen coefficients depend on the equations and on a bound for
the rank, never on the member on which we test the equations.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set HorizontalDimension
open private incidence_pieces from ZilberPink.Geometric.Incidence
noncomputable section
variable {B : ModelObj} {n r l : ℕ}

/-- Extend a finite set of coefficients simultaneously for finitely many tests. -/
theorem parameters_all {I : Type} [Finite I] {b : I → (ℂ ≃+* ℂ) → Prop}
    (h : ∀ i, ∃ S : Finset ℂ, ∀ σ, Fix σ S → b i σ) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ i, b i σ := by
  classical
  letI := Fintype.ofFinite I
  choose S hS using h
  refine ⟨Finset.univ.biUnion S,fun σ hσ i => hS i σ (hσ.mono ?_)⟩
  exact fun c hc => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩

theorem parameters_equation {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ}
    {M : B.X → Fin n → Mat r} {p : B.X → Vec l} (hU : Pfaffian B U u M) (hp : ScalarVec B p) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ A : Action B σ, Coefficients A u M p := by
  obtain ⟨S,hS⟩ := parameters_all fun i => parameters_scalar B (hU.coord i)
  obtain ⟨T,hT⟩ := parameters_all fun i : Fin n × Fin r × Fin r =>
    parameters_scalar B (hU.matrix i.1 i.2.1 i.2.2)
  obtain ⟨R,hR⟩ := parameters_all fun i => parameters_scalar B (hp i)
  refine ⟨(S ∪ T) ∪ R,fun σ hσ A => ?_⟩
  have h := hσ.mono Finset.subset_union_left
  exact ⟨fun i => hS σ (h.mono Finset.subset_union_left) i A,
    fun i a b => hT σ (h.mono Finset.subset_union_right) (i,a,b) A,
    fun i => hR σ (hσ.mono Finset.subset_union_right) i A⟩

private theorem parameters_pieces {I : Type} [Finite I] {C O : I → Set B.X}
    (hc : ∀ i, IsClosed (C i)) (ho : ∀ i, IsOpen (O i)) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ), MapsTo A.e (⋃ i, C i ∩ O i) (⋃ i, C i ∩ O i) := by
  obtain ⟨S,hS⟩ := parameters_all fun i => parameters_closed B (hc i)
  obtain ⟨T,hT⟩ := parameters_all fun i => parameters_closed B (ho i).isClosed_compl
  refine ⟨S ∪ T,fun σ hσ A x hx => ?_⟩
  obtain ⟨i,hc,ho⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,?_,?_⟩
  · rw [← hS σ (hσ.mono Finset.subset_union_left) i A]
    exact mem_image_of_mem _ hc
  by_contra hn
  have ht : A.e x ∈ (O i)ᶜ := hn
  rw [← hT σ (hσ.mono Finset.subset_union_right) i A] at ht
  exact A.e.injective.mem_set_image.mp ht ho

theorem parameters_incidence {V : Variation B.M r} (P : FlagEquation B V) (q : ℤ) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ A : Action (FlagSpace.space P) σ,
      MapsTo A.e (FlagSpace.incidence P q) (FlagSpace.incidence P q) := by
  have h : ∃ (I : Type) (_ : Finite I) (C O : I → Set (FlagSpace.space P).X),
      (∀ i, IsClosed (C i)) ∧ (∀ i, IsOpen (O i)) ∧ FlagSpace.incidence P q = ⋃ i, C i ∩ O i :=
    incidence_pieces (FlagSpace.regular_col P) (fun _ _ => FlagSpace.regular_params P _)
      (fun _ _ => FlagSpace.regular_params P _)
  obtain ⟨I,hI,C,O,hc,ho,he⟩ := h
  letI := hI
  rw [he]
  exact parameters_pieces hc ho

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Restricted monodromy and period dimension under conjugation

One finitely generated field works simultaneously for every irreducible
closed subvariety of the base. On a flag-equation patch a bound on the
moving rank gives an immersed horizontal lift satisfying an algebraic
incidence condition. Transport the dimension of that lift. The period
image bound on the other side recovers the bound on restricted
monodromy. No rationality of a transported Hodge tensor is used.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter HorizontalDimension
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} (P : FlagEquation B V)

private theorem moving_le {σ : ℂ ≃+* ℂ} (L : Action B σ) (A : Action (FlagSpace.space P) σ)
    (hs : ∀ x, FlagSpace.proj P (A.e x) = L.e (FlagSpace.proj P x))
    {n : ℕ} {u : Fin n → (FlagSpace.space P).X → ℂ} {M : (FlagSpace.space P).X → Fin n → Mat P.m}
    (hU : Pfaffian (FlagSpace.space P) (FlagSpace.rel P) u M)
    (h : Coefficients A u M (FlagSpace.params P)) (W : Subvariety B.X)
    (hc : MapsTo A.e (FlagSpace.incidence P (V.restrictedMonodromyRank W))
      (FlagSpace.incidence P (V.restrictedMonodromyRank W))) :
    V.restrictedMonodromyRank (L.var W) ≤ V.restrictedMonodromyRank W := by
  obtain ⟨g,D,_,hg,hi,hw,_,hm⟩ := exists_moving_source V (Z := W) isOpen_univ
    (by simpa using W.isIrreducible.1)
  obtain ⟨k,hk,he,hp,hr,hi'⟩ := FlagSpace.lift_incidence P hg D hm
  subst g
  obtain ⟨Z,hz⟩ := exists_locus (B := FlagSpace.space P) hk
  let E := FlagSpace.incidence P (V.restrictedMonodromyRank W)
  have hd : (A.var Z : Set (FlagSpace.space P).X) ⊆ closure ((A.var Z : Set (FlagSpace.space P).X) ∩ E) := by
    apply image_subset_iff.mpr
    apply hz.minimal _ (isClosed_closure.preimage A.e.continuous)
    filter_upwards [hz.lands,hi'] with t ht hti
    exact subset_closure ⟨(A.mem Z _).mpr ht,hc hti⟩
  obtain ⟨O,ho,ho',ho''⟩ := FlagSpace.incidence_open P _ hd
  have hl : Leaf (B := FlagSpace.space P) (C := B) (FlagSpace.rel P) (FlagSpace.params P) (FlagSpace.proj P) k :=
    ⟨hk,hi,hr,.of_forall hp⟩
  obtain ⟨b,hb,hb'⟩ := conjugate_leaf hU (FlagSpace.regular_params P) (FlagSpace.regular P) A L h hs hl hz ho ho'
  have hc' : MapsTo (FlagSpace.proj P) (Z : Set (FlagSpace.space P).X) (W : Set B.X) :=
    hz.minimal _ (W.isClosed.preimage (FlagSpace.regular P).continuous) hw.lands
  have hW : ∀ᶠ t in 𝓝 0, (FlagSpace.proj P ∘ b) t ∈ (L.var W : Set B.X) := by
    filter_upwards [hb'] with t ht
    obtain ⟨y,hy,he⟩ := ht.1
    rw [Function.comp_apply,←he,hs]
    exact (L.mem W _).mpr (hc' hy)
  have hb'' := (FlagSpace.regular P).preservesPlots hb.plot
  obtain ⟨Y,hy⟩ := exists_locus (B := B) hb''
  have hh : Y ≤ L.var W := hy.minimal _ (L.var W).isClosed hW
  have hdim : sdim W ≤ sdim Y := by
    obtain ⟨j,hj,hi⟩ := hb.immersed
    have hj' := hb''.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
    exact B.M.immersion_dim_le (B.M.height_lt_top _) hy.lands hj' (hb''.analytic_chart hj) hi
  have heq : Y = L.var W := hh.eq_or_lt.resolve_right fun hlt =>
    (sdim_strictMono B.smooth.1 hlt).not_ge ((L.sdim W).trans_le hdim)
  subst Y
  let Q := AnchorSpread.piece B (L.var W)
  have ht : sdim W + V.restrictedMonodromyRank (L.var W) ≤ sdim (L.var W) + V.restrictedMonodromyRank W :=
    FlagSpace.bound P hb.plot hb.immersed hb.param hb.horizontal (hb'.mono fun _ hx => ho'' hx) hy Q
      (Classical.arbitrary Q.B.X)
  rw [L.sdim W] at ht
  exact le_of_add_le_add_left ht

private theorem invariant_patch (P : FlagEquation B V) : Invariant (B := B) V.restrictedMonodromyRank := by
  let J := ↥(Finset.Icc 0 (V.data.a (whole B.X)))
  obtain ⟨C,hC⟩ := parameters_all fun q : J => parameters_incidence P q.val
  obtain ⟨_,u,M,hU⟩ := FlagSpace.pfaffian P
  obtain ⟨D,hD⟩ := parameters_equation hU (FlagSpace.regular_params P)
  obtain ⟨E,hE⟩ := parameters_action (FlagSpace.space P)
  obtain ⟨F,hF⟩ := parameters_map (FlagSpace.space P) B (FlagSpace.regular P)
  let S := (C ∪ D) ∪ (E ∪ F)
  have h : ∀ σ, Fix σ S → ∀ (L : Action B σ) W,
      V.restrictedMonodromyRank (L.var W) ≤ V.restrictedMonodromyRank W := by
    intro σ hσ L W
    have h₁ := hσ.mono Finset.subset_union_left
    have h₂ := hσ.mono Finset.subset_union_right
    obtain ⟨A⟩ := hE σ (h₂.mono Finset.subset_union_left)
    have hm := V.restrictedMonodromyRank_bounds W
    let q : J := ⟨V.restrictedMonodromyRank W,Finset.mem_Icc.mpr
      ⟨(Int.natCast_nonneg _).trans hm.1,hm.2.trans (V.domain_mono (le_whole W))⟩⟩
    exact moving_le P L A (hF σ (h₂.mono Finset.subset_union_right) A L) hU
      (hD σ (h₁.mono Finset.subset_union_right) A) W (hC σ (h₁.mono Finset.subset_union_left) q A)
  refine ⟨S,fun σ hσ L W => le_antisymm (h σ hσ L W) ?_⟩
  have ht := h σ.symm hσ.symm L.symm (L.var W)
  change V.restrictedMonodromyRank (L.var.symm (L.var W)) ≤ _ at ht
  rwa [L.var.symm_apply_apply] at ht

theorem invariant_monodromy (V : Variation B.M r) : Invariant (B := B) V.restrictedMonodromyRank :=
  monodromy_of_patch (fun _ P => invariant_patch P) V

/-- Every automorphism fixing these coefficients acts on the given
base and preserves both dimensions on every irreducible member. -/
theorem conjugate_dimensions (V : Variation B.M r) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, Fix σ S → Nonempty (Action B σ) ∧
      ∀ (A : Action B σ) (W : Subvariety B.X),
        V.restrictedMonodromyRank (A.var W) = V.restrictedMonodromyRank W ∧
        V.data.p (A.var W) = V.data.p W := by
  obtain ⟨S,hS⟩ := invariant_monodromy V
  obtain ⟨T,hT⟩ := parameters_action B
  refine ⟨S ∪ T,fun σ hσ => ⟨hT σ (hσ.mono Finset.subset_union_right),fun A W => ?_⟩⟩
  have hm := hS σ (hσ.mono Finset.subset_union_left) A
  exact ⟨hm W,A.period_of_monodromy V hm W⟩

theorem conjugate_weak_optima (V : Variation B.M r) {D : Set B.X} (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, Fix σ S → ∀ (A : Action B σ) W,
      A.var W ∈ optima (weakDefect (B := B) V) (inside D) ↔ W ∈ optima (weakDefect (B := B) V) (inside D) :=
  (invariant_monodromy V).weakDefect.optima hD

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## From invariance of point ranks to the arithmetic finiteness test
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set HorizontalDimension
noncomputable section
variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} {σ : ℂ ≃+* ℂ}

/-- One field works for every subvariety of this base. -/
abbrev DomainInvariant (V : Variation B.M r) := Invariant (B := B) V.data.a

theorem domainInvariant_of_points
    (h : ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) x, V.pointOrbitRank (A.e x) ≤ V.pointOrbitRank x) :
    DomainInvariant (B := B) V := by
  obtain ⟨S,hS⟩ := h
  have aux : ∀ σ, Fix σ S → ∀ (A : Action B σ) Y, V.data.a (A.var Y) ≤ V.data.a Y := by
    intro σ hs A Y
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := (V.domain_isGreatest (A.var Y)).1
    exact hy.symm.trans_le ((hS σ hs A x).trans ((V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩))
  refine ⟨S,fun σ hs A Y => le_antisymm (aux σ hs A Y) ?_⟩
  have hh := aux σ.symm hs.symm A.symm (A.var Y)
  change V.data.a (A.var.symm (A.var Y)) ≤ _ at hh
  rwa [A.var.symm_apply_apply] at hh

theorem DomainInvariant.pullback (hV : DomainInvariant (B := B) V)
    {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f) :
    DomainInvariant (B := C) (V.pullback hf) := by
  obtain ⟨S,hS⟩ := hV
  obtain ⟨T,hT⟩ := parameters_action B
  obtain ⟨U,hU⟩ := parameters_map C B hf
  refine ⟨S ∪ T ∪ U,fun σ hs A Y => ?_⟩
  obtain ⟨D⟩ := hT σ (fun c hc => hs c (by simp [hc]))
  have he : hf.imageClosure (A.var Y) = D.var (hf.imageClosure Y) :=
    hf.imageClosure_action A.e D.e (fun y => (hU σ (hs.mono Finset.subset_union_right) A D y).symm) Y
  rw [(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,he]
  exact hS σ (fun c hc => hs c (by simp [hc])) D _

theorem DomainInvariant.defect (h : DomainInvariant (B := B) V) : Invariant (B := B) V.data.e := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun σ hσ A Y => congrArg₂ (· - ·) (hS σ hσ A Y) (A.sdim Y)⟩

theorem DomainInvariant.drop (h : DomainInvariant (B := B) V) {Y : Subvariety B.X} (hd : 0 < sdim Y) :
    ConjugateCount.ConjugateDrop V Y := by
  obtain ⟨S,hS⟩ := h.defect
  refine ⟨S,fun σ hσ s hs x hx _ => ?_⟩
  let A := Action.ofField hs
  have hh := hS σ hσ A (point x)
  rw [A.point] at hh
  have hn : point x ≠ Y := ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne
  exact hh.trans_lt (hx.2 Y Subset.rfl (lt_of_le_of_ne hx.1 hn))

theorem DomainInvariant.finiteOptima_iff (h : DomainInvariant (B := B) V) :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, 0 < sdim Y → V.data.p Y = sdim Y →
      ConjugateCount.DegreeEstimate V Y := by
  rw [ConjugateCount.finiteOptima_iff_conjugate_degree]
  exact ⟨fun t Y hd hp => (t Y hd hp).2,fun t Y hd hp => ⟨h.drop hd,t Y hd hp⟩⟩

end
end ZilberPink.Coordinates.ModelConjugation
