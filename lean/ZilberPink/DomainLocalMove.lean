import ZilberPink.DomainRegular
import ZilberPink.OpenProjectionLift

/-!
# Local transport on a quotient of a domain

If left multiplication on frames commutes with the stabilizer
of the central flag, it respects equivalence of nearby flags.
It descends to a continuous germ taking holomorphic functions
back to holomorphic functions. Inverse transports preserve
regularity, even when the stabilizers are nontrivial.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hd : LocallySaturated Γ D)
    {T : Mat r} {B C : D}

private structure ClassMove (Γ : Subgroup (RationalChange r)) (B C : D) (E : D → D) where
  f : DomainQuotient Γ D → DomainQuotient Γ D
  center : f (project B) = project C
  continuous : ContinuousAt f (project B)
  projects : ∀ᶠ X in 𝓝 B, f (project X) = project (E X)
  pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ D → F} :
    Holomorphic univ (project C) v → Holomorphic univ (project B) (v ∘ f)

include hQ hI hd in
private theorem exists_classMove (E : D → D) (hE : Continuous E) (hB : E B = C)
    (ht : ∀ X, (E X).val.val = T * X.val.val)
    (hc : ∀ e ∈ flagStabilizer Γ B.val, Commute T e.l) : Nonempty (ClassMove Γ B C E) := by
  letI := PolarizedQuotient.t2Space (w := w) (a := a) Γ hQ hI
  have hp := DomainQuotient.isOpenQuotientMap hQ hd
  obtain ⟨s, h₀, hs, he⟩ := exists_continuousAt_lift hp B
  let f : DomainQuotient Γ D → DomainQuotient Γ D := project ∘ E ∘ s
  have he₀ : f (project B) = project C := by simp only [f, Function.comp_apply, h₀, hB]
  have hf : ContinuousAt f (project B) := (hp.continuous.comp hE).continuousAt.comp hs
  have hj : ∀ᶠ X in 𝓝 B, f (project X) = project (E X) := by
    have hh : Tendsto (fun X => ((s (project X)).val, X.val)) (𝓝 B) (𝓝 (B.val, B.val)) := by
      have h₁ : ContinuousAt (fun X : D => (s (project X)).val) B :=
        continuous_subtype_val.continuousAt.comp (hs.comp hp.continuous.continuousAt)
      simpa only [h₀] using (h₁.prodMk continuous_subtype_val.continuousAt).tendsto
    filter_upwards [hh.eventually (eventually_mk_eq_iff_stabilizer hQ hI B.val)] with X hX
    obtain ⟨e, hstep⟩ := hX.mp (congrArg Subtype.val (he (project X)))
    apply Subtype.ext
    apply (mk_eq_iff Γ _ _).mpr
    refine ⟨e.val, e.property.1, fun p => ?_⟩
    have hmul (A U : Mat r) : step a (A * U) p = A.mulVec '' step a U p := columnSpace_mul _ _ _
    change step a (E X).val.val p = e.val.l.mulVec '' step a (E (s (project X))).val.val p
    rw [ht, ht, hmul, hstep, ← hmul, ← hmul, ← mul_assoc, (hc e.val e.property).eq, mul_assoc, hmul]
  refine ⟨⟨f, he₀, hf, hj, ?_⟩⟩
  intro F _ _ v hv
  obtain ⟨g, hg, he⟩ := (holomorphic_at_project hQ hd univ C v).mp hv
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ T)
  have h₀' : L B.val.val = C.val.val := (ht B).symm.trans (congrArg (fun X : D => X.val.val) hB)
  refine ⟨B, rfl, g ∘ L, hg.comp_of_eq (L.analyticAt _) h₀', ?_⟩
  have htc : Tendsto E (𝓝 B) (𝓝 C) := by simpa only [hB] using hE.tendsto B
  filter_upwards [hj, htc.eventually he] with X hj he _
  change g (T * X.val.val) = v (f (project X))
  rw [← ht, hj]
  exact he (mem_univ _)

include hQ hd in
private theorem ClassMove.eventually_inverse {E A : D → D} (e : ClassMove Γ B C E)
    (f : ClassMove Γ C B A) (ht : Tendsto E (𝓝 B) (𝓝 C)) (h : Function.LeftInverse A E) :
    ∀ᶠ y in 𝓝 (project B), f.f (e.f y) = y := by
  have hh := (DomainQuotient.isOpenQuotientMap hQ hd).isOpenMap.image_mem_nhds
    (e.projects.and (ht.eventually f.projects))
  filter_upwards [hh] with y hy
  obtain ⟨X, ⟨he, hf⟩, rfl⟩ := hy
  rw [he, hf, h X]

private theorem ClassMove.regular {E A : D → D} (e : ClassMove Γ B C E)
    (f : ClassMove Γ C B A) (hl : ∀ᶠ y in 𝓝 (project B), f.f (e.f y) = y)
    (hr : ∀ᶠ y in 𝓝 (project C), e.f (f.f y) = y) {k : ℕ}
    (h : Regular univ (project (Γ := Γ) C) k) : Regular univ (project (Γ := Γ) B) k := by
  obtain ⟨p, g, hp, hg, hp₀, hg₀, hi, hj, hh⟩ := h
  have he : Tendsto e.f (𝓝 (project B)) (𝓝 (project C)) := by
    simpa only [e.center] using e.continuous.tendsto
  have ht : Tendsto g (𝓝 0) (𝓝 (project C)) := hg₀ ▸ hg.tendsto
  refine ⟨p ∘ e.f, f.f ∘ g, e.pull hp, f.continuous.comp_of_eq hg hg₀,
    (congrArg p e.center).trans hp₀, (congrArg f.f hg₀).trans f.center, ?_, ?_, ?_⟩
  · filter_upwards [hi, ht.eventually hr] with t hi hr
    exact ⟨mem_univ _, (congrArg p hr).trans hi.2⟩
  · filter_upwards [he.eventually hj, hl] with y hj hl _
    exact (congrArg f.f (hj (mem_univ _))).trans hl
  · exact fun v hv => hh (v ∘ f.f) (f.pull hv)

include hQ hI hd in
theorem regular_univ_iff_of_move (E : D ≃ₜ D) (B : D) {U : Mat r}
    (ht : ∀ X, (E X).val.val = T * X.val.val) (hu : ∀ X, (E.symm X).val.val = U * X.val.val)
    (h₁ : ∀ e ∈ flagStabilizer Γ B.val, Commute T e.l)
    (h₂ : ∀ e ∈ flagStabilizer Γ (E B).val, Commute U e.l) (k : ℕ) :
    Regular univ (project (Γ := Γ) B) k ↔ Regular univ (project (Γ := Γ) (E B)) k := by
  obtain ⟨e⟩ := exists_classMove hQ hI hd E E.continuous (B := B) rfl ht h₁
  obtain ⟨f⟩ := exists_classMove hQ hI hd E.symm E.symm.continuous (E.symm_apply_apply B) hu h₂
  have he := e.eventually_inverse hQ hd f (E.continuous.tendsto B) E.symm_apply_apply
  have ht' : Tendsto E.symm (𝓝 (E B)) (𝓝 B) := by
    simpa only [E.symm_apply_apply] using E.symm.continuous.tendsto (E B)
  have hf := f.eventually_inverse hQ hd e ht' E.apply_symm_apply
  exact ⟨f.regular e hf he, e.regular f he hf⟩

end ZilberPink.Coordinates.DomainQuotient
