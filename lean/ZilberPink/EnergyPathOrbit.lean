import ZilberPink.AACCover

/-!
# Monodromy and the reachable part of a fiber

For an arbitrary covering, the monodromy orbit of a
point is exactly the part of its fiber that can be
reached from it by a continuous path.
-/

namespace ZilberPink.PathCover

open Set Path.Homotopic.Quotient

variable {U Ω Y : Type*} [TopologicalSpace U] [TopologicalSpace Ω] [TopologicalSpace Y]
  {π : Ω → U} (hc : IsCoveringMap π) {w : U}

def reachedFiber (π : Ω → U) (x : Ω) : Set Ω := {v | π v = π x ∧ Joined x v}

@[implicit_reducible] noncomputable def basedFiberAction (w : U) :
    MulAction (FundamentalGroup U w) ↥(π ⁻¹' {w}) where
  smul g := hc.monodromy g.toPath
  one_smul u := congrFun hc.monodromy_refl u
  mul_smul a b u := hc.monodromy_trans_apply b.toPath a.toPath u

theorem orbit_eq_reachedFiber (u : π ⁻¹' {w}) :
    letI := basedFiberAction hc w
    Subtype.val '' MulAction.orbit (FundamentalGroup U w) u = reachedFiber π u.val := by
  letI := basedFiberAction hc w
  ext x
  constructor
  · rintro ⟨y,⟨g,hg⟩,rfl⟩
    have he : π y.val = π u.val := y.2.trans u.2.symm
    refine ⟨he,?_⟩
    obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
    change hc.monodromy g.toPath u = y at hg
    rw [← hγ] at hg
    let h₀ := γ.source.trans u.2.symm
    let F := hc.liftPath γ u.val h₀
    have ht : F 1 = y.val := congrArg Subtype.val hg
    exact ⟨⟨F,hc.liftPath_zero ..,ht⟩⟩
  rintro ⟨hx,⟨γ⟩⟩
  let y : π ⁻¹' {w} := ⟨x,hx.trans u.2⟩
  let δ := (γ.map hc.continuous).cast u.2.symm y.2.symm
  refine ⟨y,⟨FundamentalGroup.fromPath (mk δ),Subtype.ext ?_⟩,rfl⟩
  have he : γ.toContinuousMap = hc.liftPath δ u.val (δ.source.trans u.2.symm) :=
    (hc.eq_liftPath_iff' _).mpr ⟨rfl,γ.source⟩
  change hc.liftPath δ u.val (δ.source.trans u.2.symm) 1 = x
  rw [← he]
  exact γ.target

theorem orbit_ncard_reachedFiber (u : π ⁻¹' {w}) :
    letI := basedFiberAction hc w
    (MulAction.orbit (FundamentalGroup U w) u).ncard = (reachedFiber π u.val).ncard := by
  letI := basedFiberAction hc w
  rw [← orbit_eq_reachedFiber hc u,ncard_image_of_injective _ Subtype.val_injective]

theorem monodromy_natural {σ : Y → U} (hσ : IsCoveringMap σ) {f : Ω → Y}
    (hf : Continuous f) (he : ∀ x, σ (f x) = π x) {z : U}
    (γ : Path.Homotopic.Quotient w z) (u : π ⁻¹' {w}) :
    f (hc.monodromy γ u).val = (hσ.monodromy γ ⟨f u.val,(he _).trans u.2⟩).val := by
  obtain ⟨δ,rfl⟩ := mk_surjective γ
  let L := hc.liftPath δ u.val (δ.source.trans u.2.symm)
  let K : C(unitInterval,Y) := ⟨fun t => f (L t),hf.comp L.continuous⟩
  have h : K = hσ.liftPath δ (f u.val) (δ.source.trans ((he _).trans u.2).symm) := by
    apply (hσ.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => (he _).trans ?_,?_⟩
    · exact congrFun (hc.liftPath_lifts δ u.val _) t
    · exact congrArg f (hc.liftPath_zero ..)
  exact DFunLike.congr_fun h 1

end ZilberPink.PathCover
