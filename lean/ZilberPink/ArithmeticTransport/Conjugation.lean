import ZilberPink.ArithmeticTransport.Labels
import ZilberPink.ArithmeticTransport.ParameterSpace
import ZilberPink.CharacterAction
import ZilberPink.TernaryRigidity.Convergence
import ZilberPink.TraceCorrespondence.PairedLoops

/-!
# Transport commutes with conjugation up to a new path

Conjugate two connected actions reachable from one another. The new
actions can be joined, though the pointwise image of a path need not
be continuous.
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function Filter Set RiemannCover AffineTest
open scoped Topology
open private Test.finite_tests from ZilberPink.RiemannArithmeticSpecialize
open private test_chart_range from ZilberPink.FamilyComparison.ConjugatePath
noncomputable section
variable {P : Finset ℂ} (b : PathCover.punctured P) {n : ℕ}

private theorem fix_eval (p : MvPolynomial (Fin n) ℂ) :
    ∀ᶠ σ in fixing b, ∀ x, MvPolynomial.eval (σ.val ∘ x) p = σ.val (MvPolynomial.eval x p) := by
  refine ⟨p.coeffs, fun σ h x => ?_⟩
  have he : p.map σ.val.symm.toRingHom = p := by
    ext i
    rw [MvPolynomial.coeff_map]
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]
    exact σ.val.symm_apply_eq.mpr (h _ (MvPolynomial.coeff_mem_coeffs i hi)).symm
  rw [RationalEquations.eval_comp_aut, he]

private theorem fix_set {A : Set (Vec n)} (h : Test A) :
    ∀ᶠ σ in fixing b, MapsTo (fun x => σ.val ∘ x) A A := by
  obtain ⟨F, hF⟩ := Test.finite_tests h
  filter_upwards [F.finite_toSet.eventually_all.mpr (fun p _ => fix_eval b p)] with σ hσ x hx
  refine hF _ hx _ fun p hp => ?_
  rw [hσ p hp]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.val.injective (h.trans (map_zero σ.val).symm)⟩

private theorem fix_vec (u : Vec n) : ∀ᶠ σ in fixing b, σ.val ∘ u = u :=
  ⟨Finset.univ.image u, fun _ h => funext fun _ => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
    (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0) (y z : T.M.Points)

include L hj in
theorem ChartFamily.eventual_map :
    ∀ᶠ σ in fixing b, ∃ H : D.ChartMap j σ.val, H.act y = y ∧ H.act z = z := by
  let v := T.M.chart j ∘ T.M.value
  obtain ⟨p, hp⟩ := L.polynomial
  filter_upwards [fix_set b (test_chart_range T.M j), fix_eval b p, fix_vec b (v y), fix_vec b (v z)] with σ hσ he hy hz
  have ht (x : T.M.Points) : ∃ t : T.M.Points, v t = σ.val ∘ v x := by
    obtain ⟨t, _, hh⟩ := hσ (show v x ∈ _ from ⟨_, hj _, rfl⟩)
    exact ⟨T.M.point t, hh⟩
  choose u hu using ht
  have hi : Injective v := fun _ _ e => congrArg T.M.point (ProjectiveModel.eq_of_chart_eq (hj _) (hj _) e)
  refine ⟨⟨u, hu, ?_, ?_⟩, hi ((hu _).trans hy), hi ((hu _).trans hz)⟩
  · intro x t
    have h := Moments.deleted_map_iff L.sites (v x) σ.val t
    rw [←hu x] at h
    simpa only [v, comp_apply, L.poles] using h
  · intro x
    rw [←L.marks,←L.marks]
    change σ.val (L.sectionValue (v x)) = L.sectionValue (v (u x))
    rw [hu, hp, hp, he]

end
end ZilberPink.Energy.Characters.Family

/-!
## Discrete observations of completed loops

Any continuous discrete observation can be read from the labels of a
connected finite cover. Conjugating that cover precomposes the observation
with the inverse automorphism on completed loops
-/

namespace ZilberPink.RiemannCover
open Function Set Filter Trace Energy.Characters
open scoped Topology
noncomputable section
variable {X : Plane} {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    (a : Completed X.w → A) (hc : Continuous a)

include hc in
theorem label_factor :
    ∃ (d : ℕ) (f : X.G → Fin d → Fin d) (r : (Fin d → Fin d) → A),
      RealizedAt X f ∧ r ∘ f = a ∘ eta _ := by
  classical
  have hm : ∀ᶠ h in 𝓝 (1 : Completed X.w), ∀ g ∈ (univ : Set (Completed X.w)), a (g*h) = a g := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro g _
    have hu : Continuous (fun x : Completed X.w × Completed X.w => (a (x.2*x.1), a x.2)) :=
      (hc.comp (continuous_snd.mul continuous_fst)).prodMk (hc.comp continuous_snd)
    exact (hu.tendsto (1, g)).eventually ((isOpen_discrete {v : A × A | v.1 = v.2}).eventually_mem
      (show a (g*1) = a g by rw [mul_one]))
  obtain ⟨n, M, t, _, hM, ht⟩ := exists_turn_nbhd 1 hm
  letI := Fintype.ofFinite (M.layer X.w)
  let L := (Fintype.equivFin (M.layer X.w)).symm
  let f := M.read L
  have he (g h : X.G) (e : f g = f h) : a (eta _ g) = a (eta _ h) := by
    have hp : M.permutes X.w g = M.permutes X.w h := by
      apply Equiv.ext
      intro v
      obtain ⟨i, rfl⟩ := L.surjective v
      rw [← M.read_eq,← M.read_eq]
      exact congrArg L (congrFun e i)
    have hh := ht (h⁻¹*g) (by rw [map_mul, map_inv, hp, inv_mul_cancel, map_one])
    simpa only [map_mul, map_inv, mul_inv_cancel_left] using hh (eta _ h) (mem_univ _)
  let r := fun z => if h : z ∈ range f then a (eta _ h.choose) else a 1
  refine ⟨_, f, r,⟨n, M, L, hM, rfl⟩, funext fun g => ?_⟩
  have h := mem_range_self (f := f) g
  simp only [comp_apply, r, dif_pos h]
  exact he _ _ h.choose_spec

include hc in
theorem Relabels.evaluate {d : ℕ} {s : baseAut X.w} {f g : X.G → Fin d → Fin d}
    (h : Relabels s.val X X f g) (r : (Fin d → Fin d) → A) (he : r ∘ f = a ∘ eta _) :
    r ∘ g = a ∘ profiniteAction X.w s⁻¹ ∘ eta _ := by
  obtain ⟨n, M, L, rfl, hg⟩ := h.fixed
  let T (v : Completed X.w) (i : Fin d) := L.symm (M.turn X.w v (L i))
  have hT : Continuous T := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := L.symm)).comp (M.continuous_turn X.w (L i))
  have eq : r ∘ T = a := (dense_eta X.G).equalizer (continuous_of_discreteTopology.comp hT) hc (by
    funext u
    change r (T (eta _ u)) = _
    have hu : T (eta _ u) = M.read L u := by unfold T; rw [M.turn_eta]; rfl
    rw [hu]
    exact congrFun he u)
  funext u
  rw [←eq]
  exact congrArg r (funext fun i => L.eq_symm_apply.mpr (hg u i))

end
end ZilberPink.RiemannCover

namespace ZilberPink.Energy.Characters.Family
open Function Set RiemannCover
noncomputable section
variable {B A C : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) {y z : B}

/-- Lift a path of observations to a path of labels. -/
theorem lift_observations (r : C → A) (f : (D.X y).G → C) {v : (D.X z).G → A}
    (h : Joined (⟨y, r ∘ f⟩ : (D.sheets A).Total) ⟨z, v⟩) :
    ∃ g, Joined (⟨y, f⟩ : (D.sheets C).Total) ⟨z, g⟩ ∧ r ∘ g = v := by
  obtain ⟨γ⟩ := h
  let p := γ.map (D.sheets A).continuous_proj
  let F := (D.sheets C).covering.liftPath p.toContinuousMap ⟨y, f⟩ p.source
  have hF : (F 1).proj = z := (congrFun ((D.sheets C).covering.liftPath_lifts ..) 1).trans p.target
  have ht : ∃ g, F 1 = ⟨z, g⟩ := by
    generalize F 1 = u at hF ⊢
    obtain ⟨x, g⟩ := u
    change x = z at hF
    subst x
    exact ⟨g, rfl⟩
  obtain ⟨g, hg⟩ := ht
  let δ : Path (⟨y, f⟩ : (D.sheets C).Total) ⟨z, g⟩ := ⟨F,(D.sheets C).covering.liftPath_zero .., hg⟩
  have he := (D.sheets A).covering.eq_of_comp_eq ((D.continuous_mapRaw r).comp δ.continuous)
    γ.continuous ((D.sheets C).covering.liftPath_lifts p.toContinuousMap ⟨y, f⟩ p.source)
    0 ((congrArg (D.mapRaw r) δ.source).trans γ.source.symm)
  have hh : (⟨z, r ∘ g⟩ : (D.sheets A).Total) = ⟨z, v⟩ :=
    (congrArg (D.mapRaw r) δ.target).symm.trans ((congrFun he 1).trans γ.target)
  exact ⟨g,⟨δ⟩, eq_of_heq (Sheets.Total.mk.inj hh).2⟩

def CarriesLabels (y z : B) (s : baseAut (D.X y).w) (σ : baseAut (D.X z).w) : Prop :=
  ∀ (d : ℕ) (f : (D.X y).G → Fin d → Fin d) (g : (D.X z).G → Fin d → Fin d),
    RealizedAt (D.X y) f → Joined (⟨y, f⟩ : D.Markings d) ⟨z, g⟩ →
      ∃ f' g', Relabels s.val (D.X y) (D.X y) f f' ∧ Relabels σ.val (D.X z) (D.X z) g g' ∧
        Joined (⟨y, f'⟩ : D.Markings d) ⟨z, g'⟩

variable {D} {s : baseAut (D.X y).w} {σ : baseAut (D.X z).w}

theorem CarriesLabels.joined [TopologicalSpace A] [DiscreteTopology A] (h : D.CarriesLabels y z s σ)
    {a : Completed (D.X y).w → A} {b : Completed (D.X z).w → A}
    (ha : Continuous a) (hb : Continuous b)
    (hj : Joined (⟨y, a ∘ Trace.eta _⟩ : (D.sheets A).Total) ⟨z, b ∘ Trace.eta _⟩) :
    Joined (⟨y, a ∘ profiniteAction _ s⁻¹ ∘ Trace.eta _⟩ : (D.sheets A).Total)
      ⟨z, b ∘ profiniteAction _ σ⁻¹ ∘ Trace.eta _⟩ := by
  obtain ⟨d, f, r, hf, he⟩ := label_factor (X := D.X y) a ha
  obtain ⟨g, hg, hg'⟩ := D.lift_observations r f (he.symm ▸ hj)
  obtain ⟨f', g', hf', hg'', ht⟩ := h d f g hf hg
  rw [←hf'.evaluate a ha r he,←hg''.evaluate b hb r hg']
  exact ⟨ht.some.map (D.continuous_mapRaw r)⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Conjugation sends joined connected actions to joined actions
-/

namespace ZilberPink.Energy.Characters.Family.ChartMap
open Function Set Filter Coordinates RiemannCover
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n} {σ : ℂ ≃+* ℂ}
    (H : D.ChartMap j σ) (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0)
    {d : ℕ} {u v : D.Markings d}

theorem fixed_relabeled (x : T.M.Points) (hx : H.act x = x)
    (f : (D.X x).G → Fin d → Fin d) (h : RealizedAt (D.X x) f) :
    ∃ g, Relabels σ (D.X x) (D.X x) f g ∧ H.relabel ⟨x, f⟩ = ⟨x, g⟩ := by
  let w : D.Markings d := ⟨x, f⟩
  have e : (H.relabel w).proj = x := hx
  have he : Relabels σ (D.X x) (D.X (H.relabel w).proj) f (H.relabel w).label := H.relabels (u := w) h
  change ∃ g, Relabels σ (D.X x) (D.X x) f g ∧ H.relabel w = ⟨x, g⟩
  generalize H.relabel w = a at e he ⊢
  obtain ⟨t, g⟩ := a
  change t = x at e
  subst t
  exact ⟨g, he, rfl⟩

include L hj

private theorem joined_subsequence (b : ℕ → D.Markings d) (hu : D.IsLabeling u)
    (hb : ∀ k, D.IsLabeling (b k)) (h : Tendsto b atTop (𝓝 u)) :
    ∃ k, Joined (H.relabel u) (H.relabel (b k)) := by
  obtain ⟨φ, n, m, a, r, ha, hr, ht⟩ := D.compact_labels hj b u hb h
  have he (w : D.Bundle d n m) : σ ∘ D.coordinates j w ∈ range (D.coordinates j) :=
    ⟨H.move w, H.move_coordinates w⟩
  have hh := (test_coordinates L hj).eventually_joined_map σ (he r)
  obtain ⟨k, hk⟩ := (ht.eventually hh).exists
  have hk' := hk (he (a k))
  change JoinedIn _ (σ ∘ D.coordinates j r) (σ ∘ D.coordinates j (a k)) at hk'
  rw [←H.move_coordinates,←H.move_coordinates] at hk'
  refine ⟨φ k, ?_⟩
  rw [←hr,←ha k, H.relabel_sheet r (hr.symm ▸ hu), H.relabel_sheet _ ((ha k).symm ▸ hb (φ k))]
  exact joined_sheets hj hk'

/-- The new path need not project to the pointwise conjugate of the old path. -/
theorem joined (hu : D.IsLabeling u) (h : Joined u v) :
    Joined (H.relabel u) (H.relabel v) := by
  obtain ⟨γ⟩ := h
  have hg (t : unitInterval) : D.IsLabeling (γ t) :=
    IsLabeling.joined D hu ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩
  let W := fun t => H.relabel (γ t)
  have hw (t : unitInterval) : ∀ᶠ s in 𝓝 t, Joined (W t) (W s) := by
    by_contra hn
    have hd : t ∈ closure {s | ¬ Joined (W t) (W s)} := mem_closure_iff_frequently.mpr (not_eventually.mp hn)
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hd
    obtain ⟨k, hk⟩ := H.joined_subsequence L hj (γ ∘ s) (hg t) (fun k => hg (s k))
      ((γ.continuous.tendsto t).comp ht)
    exact hs k hk
  have h' : IsLocallyConstant (fun t => Joined (W 0) (W t)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (hw t).mono
      fun _ h => propext ⟨fun k => k.trans h.symm, fun k => k.trans h⟩
  have ht := h'.apply_eq_of_preconnectedSpace 0 1
  change Joined (W 0) (W 0) = Joined (W 0) (W 1) at ht
  have he := ht.mp (Joined.refl (W 0))
  simpa only [W, γ.source, γ.target] using he

end
end ZilberPink.Energy.Characters.Family.ChartMap

namespace ZilberPink.Energy.Characters.Family.ChartFamily
open Function Set Filter Coordinates RiemannCover
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
    (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0) (y z : T.M.Points)
include L hj

theorem carries_labels (s : baseAut (D.X y).w) (σ : baseAut (D.X z).w)
    (he : s.val = σ.val) (H : D.ChartMap j σ.val) (hy : H.act y = y) (hz : H.act z = z) :
    D.CarriesLabels y z s σ := by
  intro d f g hf h
  have hg : RealizedAt (D.X z) g := IsLabeling.joined D (u := ⟨y, f⟩) (v := ⟨z, g⟩) hf h
  obtain ⟨u, hu, eu⟩ := H.fixed_relabeled y hy f hf
  obtain ⟨v, hv, ev⟩ := H.fixed_relabeled z hz g hg
  rw [←he] at hu
  exact ⟨u, v, hu, hv, eu ▸ ev ▸ H.joined L hj (u := ⟨y, f⟩) (v := ⟨z, g⟩) hf h⟩

theorem eventual_labels :
    ∀ᶠ σ in fixing (D.X z).w, ∃ s : baseAut (D.X y).w, s.val = σ.val ∧ D.CarriesLabels y z s σ := by
  filter_upwards [L.eventual_map (D.X z).w hj y z] with σ h
  obtain ⟨H, hy, hz⟩ := h
  have he : σ.val ∈ baseAut (D.X y).w :=
    ⟨(H.mark y).trans (congrArg (fun w => (D.X w).w.val) hy), by simpa only [hy] using H.puncture y⟩
  exact ⟨⟨σ.val, he⟩, rfl, carries_labels L hj y z _ _ rfl H hy hz⟩

end
end ZilberPink.Energy.Characters.Family.ChartFamily
