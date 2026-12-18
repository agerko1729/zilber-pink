import ZilberPink.SingleGraph

/-!
# Injective analytic projections

Eliminate one vertical coordinate at a time. The equations for the
projected germ allow us to apply induction. A holomorphic section
of the projected germ lifts through the single-valued fiber.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Module Set Weierstrass
open scoped Topology

private theorem project_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Set (E × ℂ)} {x : E} {w : ℂ}
    (hs : ZerosAt S (x, w)) (hm : (x, w) ∈ S) (hi : InjOn Prod.fst S) :
    ∃ R : Set E, ZerosAt R x ∧ x ∈ R ∧ R ⊆ Prod.fst '' S ∧
      (∀ᶠ v in 𝓝 (x, w), v ∈ S → v.1 ∈ R) ∧
      ∀ {d : ℕ} {q : Vec d → E} {t : Vec d}, AnalyticAt ℂ q t → q t = x →
        (∀ᶠ y in 𝓝 t, q y ∈ R) →
        ∃ g : Vec d → ℂ, AnalyticAt ℂ g t ∧ g t = w ∧ ∀ᶠ y in 𝓝 t, (q y, g y) ∈ S := by
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let F : Vec (finrank ℂ E) × ℂ → E × ℂ := fun u => (e.symm u.1, u.2)
  have hF : AnalyticAt ℂ F (e x, w) :=
    ((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  have he : F (e x, w) = (x, w) := by simp [F]
  have hS := hs.preimage hF he
  have hv : Vertical (F ⁻¹' S) (e x) w := by
    apply vertical_of_equations hS
    have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    apply (hn.frequently.filter_mono nhdsWithin_le_nhds).mono
    intro z hz h
    have hz' : (x, w + z) ∈ S := by simpa [F] using h
    exact hz (add_eq_left.mp (congrArg Prod.snd (hi hz' hm rfl)))
  obtain ⟨I, hI, a, _⟩ := hv.zero_patch hS univ_mem
  letI := hI
  let R := e ⁻¹' a.projection
  have hr (u : E) : u ∈ R ↔ ∃ z ∈ a.U, (u, z) ∈ S := by
    simp only [R, mem_preimage, FiberPatch.projection, mem_setOf_eq, F,
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨R, a.zeros.preimage (e.toContinuousLinearMap.analyticAt x) rfl,
    (hr x).mpr ⟨w, mem_of_mem_nhds a.near, hm⟩, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, _, hz⟩ := (hr u).mp hu
    exact ⟨(u, z), hz, rfl⟩
  · filter_upwards [continuous_snd.continuousAt.tendsto.eventually a.near] with v hv hs
    exact (hr _).mpr ⟨v.2, hv, hs⟩
  · intro d q t hq ht hl
    let b := a.pullback ((e.toContinuousLinearMap.analyticAt _).comp hq) (congrArg e ht)
    let T := {p : Vec d × ℂ | ((e ∘ q) p.1, p.2) ∈ F ⁻¹' S}
    have hh (y : Vec d) (z : ℂ) : (y, z) ∈ T ↔ (q y, z) ∈ S := by simp [T, F]
    have ha : AnalyticAt ℂ (e ∘ q) t := (e.toContinuousLinearMap.analyticAt _).comp hq
    have hT : ZerosAt T (t, w) :=
      hS.preimage ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) (by simp [ht])
    have hu : ∀ᶠ y in 𝓝 t, ∃! z, (y, z) ∈ T ∧ z ∈ b.U := by
      filter_upwards [hl] with y hy
      obtain ⟨z, hz, hm⟩ := (hr _).mp hy
      exact ⟨z, ⟨(hh y z).mpr hm, hz⟩,
        fun v hv => congrArg Prod.snd (hi ((hh y v).mp hv.1) hm rfl)⟩
    obtain ⟨g, hg, hg₀, he⟩ := b.single_graph hT hu
    exact ⟨g, hg, hg₀, he.mono fun _ h => (hh _ _).mp h⟩

/-- The projected germ is contained in no proper holomorphic zero
germ. Together with germ injectivity, this yields a holomorphic
graph over an entire neighborhood of the base point. -/
theorem exists_analytic_graph {d k : ℕ} {S : Set (Vec d × Vec k)}
    {x : Vec d} {w : Vec k} (hs : ZerosAt S (x, w)) (hm : (x, w) ∈ S)
    (hi : InjOn Prod.fst S)
    (ht : ∀ T : Set (Vec d), ZerosAt T x →
      (∀ᶠ p in 𝓝 (x, w), p ∈ S → p.1 ∈ T) → T ∈ 𝓝 x) :
    ∃ q : Vec d → Vec k, AnalyticAt ℂ q x ∧ q x = w ∧ ∀ᶠ y in 𝓝 x, (y, q y) ∈ S := by
  induction k with
  | zero =>
    refine ⟨fun _ => w, analyticAt_const, rfl, ?_⟩
    apply ht {y | (y, w) ∈ S} (hs.preimage (analyticAt_id.prod analyticAt_const) rfl)
    exact .of_forall fun ⟨_, u⟩ hu => (Subsingleton.elim u w) ▸ hu
  | succ k ih =>
    let F : (Vec d × Vec k) × ℂ → Vec d × Vec (k + 1) :=
      fun u => (u.1.1, Fin.cons u.2 u.1.2)
    let G : Vec d × Vec (k + 1) → (Vec d × Vec k) × ℂ :=
      fun u => ((u.1, Fin.tail u.2), u.2 0)
    have hFG (u) : F (G u) = u := by simp [F, G]
    have hGF (u) : G (F u) = u := by simp [F, G]
    have hF (u) : AnalyticAt ℂ F u := by
      apply (analyticAt_fst.comp analyticAt_fst).prod
      exact analyticAt_pi_iff.mpr (Fin.cases analyticAt_snd
        (fun i => analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i))
    have hG : Continuous G := by
      unfold G Fin.tail
      fun_prop
    have hI : InjOn (fun p : (Vec d × Vec k) × ℂ => p.1.1) (F ⁻¹' S) := by
      intro p hp q hq he
      exact (hGF p).symm.trans ((congrArg G (hi hp hq he)).trans (hGF q))
    obtain ⟨R, hR, hr, hsub, hnear, hlift⟩ := project_one
      (hs.preimage (hF (G (x, w))) (hFG _)) (show F (G (x, w)) ∈ S by rwa [hFG])
      (fun p hp q hq he => hI hp hq (congrArg Prod.fst he))
    have hiR : InjOn Prod.fst R := by
      intro p hp q hq he
      obtain ⟨u, hu, rfl⟩ := hsub hp
      obtain ⟨v, hv, rfl⟩ := hsub hq
      exact congrArg Prod.fst (hI hu hv he)
    have htR : ∀ T : Set (Vec d), ZerosAt T x →
        (∀ᶠ p in 𝓝 (x, Fin.tail w), p ∈ R → p.1 ∈ T) → T ∈ 𝓝 x := by
      intro T hT hh
      apply ht T hT
      filter_upwards [(hG.tendsto (x, w)).eventually hnear,
        ((continuous_fst.comp hG).tendsto (x, w)).eventually hh] with u hu hu' h
      exact hu' (hu (show F (G u) ∈ S by rwa [hFG]))
    obtain ⟨q, hq, hc, hq'⟩ := ih hR hr hiR htR
    obtain ⟨g, hg, hg₀, he⟩ := hlift (analyticAt_id.prod hq) (Prod.ext rfl hc) hq'
    refine ⟨fun t => Fin.cons (g t) (q t), ?_, ?_, he⟩
    · exact analyticAt_pi_iff.mpr (Fin.cases hg (fun i => analyticAt_pi_iff.mp hq i))
    · change Fin.cons (g x) (q x) = w
      rw [hg₀, hc, Fin.cons_self_tail]

end ZilberPink.Coordinates
