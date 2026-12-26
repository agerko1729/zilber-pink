import ZilberPink.Spectrum.ModularMidpoint
import ZilberPink.Spectrum.Limits

/-! # Logarithmic prices of one spectral point on every placement -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {mode : OrderKind}
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Field K] [NumberField K] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap mode.rel f)
include hf

private theorem normalize_at {τ : Type} [Fintype τ] [DecidableEq τ] [Nontrivial τ] (p : τ → ι) :
    ∃ g : Tensor τ K →+* ℝ, MonotoneMap mode.rel g ∧
      ∀ x, Real.log (f (place p x)) = width f (Finset.univ.image p) * Real.log (g x) := by
  cases mode with
  | ordinary => exact normalize_placement p f hf
  | modular => exact normalize_modular_placement p f hf

private theorem interpolate_at {p q : ι} (h : p ≠ q) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : Tensor (Option ι) K →+* ℝ, MonotoneMap mode.rel g ∧ (∀ x, g (pad x) = f x) ∧
      (∀ a b, wireDist g (some a) (some b) = wireDist f a b) ∧
      wireDist g none (some p) = t * wireDist f p q ∧
      wireDist g none (some q) = (1-t) * wireDist f p q := by
  cases mode with
  | ordinary => exact interpolate f hf h t ht ht'
  | modular => exact modular_interpolate f hf h t ht ht'

theorem realize_family {X : Type*} (i : X → ι) :
    ∃ (W : Config X → ℝ) (G : SpectralFamily K mode W),
      (∀ C, W C ∈ Set.Icc 0 1) ∧
      (∀ a b, W (Config.pair a b) = wireDist f (i a) (i b)) ∧
      (∀ C x, G.prices C x = Real.log (f (place (i ∘ C.point) x))) := by
  classical
  let W (C : Config X) := width f (Finset.univ.image (i ∘ C.point))
  have hm : MonotoneMap (· ≤ ·) f := fun _ _ h => hf _ _ (mode.of_le h)
  have hu := width_univ f hm
  choose g hg hv using fun C : Config X => normalize_at (mode := mode) f hf (i ∘ C.point)
  let G : SpectralFamily K mode W := ⟨g, hg, by
    intro C D p hp x
    unfold W
    rw [← hv, ← hv, place_comp, hp, Function.comp_assoc]⟩
  refine ⟨W, G, fun C => ⟨width_nonneg f hm _, (width_mono f hm (Finset.subset_univ _)).trans_eq hu⟩,
    ?_, fun C x => (hv C x).symm⟩
  intro a b
  unfold W
  rw [← width_pair]
  congr 1
  ext y
  simp [Config.pair, Config.of, Function.comp_def, or_comm]

end
end ZilberPink.Spectrum.Tensor

/-!
## Finite lists of iterated geodesic insertions

At every insertion the previously assigned set contains the
endpoints of each of its segments. Old spectral evaluations
and all distances between assigned labels are preserved.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {mode : OrderKind}

inductive Expr (ι : Type)
  | original (x : ι)
  | along (a b : Expr ι) (t : Set.Icc (0:ℝ) 1)

namespace Tensor
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem place_some (x : Tensor ι K) : place some x = pad x := by
  refine Quotient.inductionOn x fun A => eq_iff.mpr ?_
  change (Raw.merge some A).Same A.pad
  constructor
  · let u : ∀ j, (Raw.merge some A).site j → A.pad.site j :=
      Option.rec (fun _ => ()) (fun i y => y ⟨i, rfl⟩)
    exact Raw.restr_of_val u fun _ => rfl
  exact Raw.restr_of_val (fun j y i => (congrArg A.pad.site i.property.symm).mp y) fun _ => rfl

variable [Nontrivial ι] [NumberField K] (f : Tensor ι K →+* ℝ)

private theorem insert_point (hf : MonotoneMap mode.rel f) (p q : ι) (t : Set.Icc (0:ℝ) 1) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Nontrivial τ)
      (g : Tensor τ K →+* ℝ) (j : ι → τ) (z : τ), MonotoneMap mode.rel g ∧
      (∀ x, g (place j x) = f x) ∧ (∀ a b, wireDist g (j a) (j b) = wireDist f a b) ∧
      wireDist g (j p) z = (t:ℝ) * wireDist f p q ∧
      wireDist g z (j q) = (1-(t:ℝ)) * wireDist f p q := by
  by_cases he : p = q
  · subst q
    refine ⟨ι, inferInstance, inferInstance, inferInstance, f, id, p, hf,
      fun x => by rw [place_id], fun _ _ => rfl, ?_⟩
    simp [wireDist, wire_self]
  obtain ⟨g, hg, hpad, hold, hl, hr⟩ := interpolate_at (mode := mode) f hf he t t.2.1 t.2.2
  refine ⟨Option ι, inferInstance, inferInstance, inferInstance, g, some, none, hg,
    fun x => by rw [place_some, hpad], hold, ?_, hr⟩
  exact ((wireDist_laws g (fun _ _ h => hg _ _ (mode.of_le h)) (some p) none none).2.2.1).trans hl

private def Stored (s : Set (Expr ι)) : Prop :=
  (∀ x, Expr.original x ∈ s) ∧ (∀ a b t, Expr.along a b t ∈ s → a ∈ s ∧ b ∈ s) ∧
  ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Nontrivial τ)
    (g : Tensor τ K →+* ℝ) (i : Expr ι → τ), MonotoneMap mode.rel g ∧
    (∀ x, g (place (i ∘ Expr.original) x) = f x) ∧
    ∀ a b t, Expr.along a b t ∈ s →
      wireDist g (i a) (i (.along a b t)) = (t:ℝ) * wireDist g (i a) (i b) ∧
      wireDist g (i (.along a b t)) (i b) = (1-(t:ℝ)) * wireDist g (i a) (i b)

private theorem initial (hf : MonotoneMap mode.rel f) : Stored (mode := mode) f (Set.range Expr.original) := by
  let i : Expr ι → ι
    | .original p => p
    | .along _ _ _ => Classical.arbitrary ι
  refine ⟨Set.mem_range_self, by simp, ι, inferInstance, inferInstance, inferInstance, f, i, hf, ?_, by simp⟩
  intro x
  change f (place id x) = f x
  rw [place_id]

omit [Nontrivial ι] in
private theorem add_node {s : Set (Expr ι)} (hs : Stored (mode := mode) f s) {a b : Expr ι}
    (ha : a ∈ s) (hb : b ∈ s) (t : Set.Icc (0:ℝ) 1) : Stored (mode := mode) f (insert (.along a b t) s) := by
  classical
  by_cases he : Expr.along a b t ∈ s
  · rwa [Set.insert_eq_of_mem he]
  obtain ⟨ho, hs, τ, hτ, dτ, nτ, g, i, hg, hf, hseg⟩ := hs
  obtain ⟨υ, hυ, dυ, nυ, k, j, z, hk, hval, hold, hl, hr⟩ := insert_point g hg (i a) (i b) t
  let v := Function.update (j ∘ i) (.along a b t) z
  have hv {c : Expr ι} (hc : c ∈ s) : v c = j (i c) :=
    Function.update_of_ne (show c ≠ Expr.along a b t from fun h => he (h ▸ hc)) ..
  refine ⟨fun p => Set.mem_insert_of_mem _ (ho p), ?_, υ, hυ, dυ, nυ, k, v, hk, ?_, ?_⟩
  · intro c d u hu
    rcases hu with heq | hu
    · cases heq
      exact ⟨Set.mem_insert_of_mem _ ha, Set.mem_insert_of_mem _ hb⟩
    obtain ⟨hc, hd⟩ := hs c d u hu
    exact ⟨Set.mem_insert_of_mem _ hc, Set.mem_insert_of_mem _ hd⟩
  · intro x
    have hh : v ∘ Expr.original = j ∘ (i ∘ Expr.original) := funext fun p => hv (ho p)
    rw [hh, ← place_comp, hval, hf]
  intro c d u hu
  rcases hu with heq | hu
  · cases heq
    have hz : v (.along a b t) = z := Function.update_self ..
    rw [hv ha, hv hb, hz, hold]
    exact ⟨hl, hr⟩
  obtain ⟨hc, hd⟩ := hs c d u hu
  rw [hv hc, hv hd, hv hu, hold, hold, hold]
  exact hseg c d u hu

omit [Nontrivial ι] in
private theorem expand (c : Expr ι) {s : Set (Expr ι)} (hs : Stored (mode := mode) f s) :
    ∃ u, s ⊆ u ∧ c ∈ u ∧ Stored (mode := mode) f u := by
  induction c generalizing s with
  | original p => exact ⟨s, Set.Subset.rfl, hs.1 p, hs⟩
  | along a b t ia ib =>
    obtain ⟨u, hu, ha, hsu⟩ := ia hs
    obtain ⟨v, hv, hb, hsv⟩ := ib hsu
    exact ⟨insert (.along a b t) v, (hu.trans hv).trans (Set.subset_insert _ _),
      Set.mem_insert _ _, add_node f hsv (hv ha) hb t⟩

theorem finite_expr (hf : MonotoneMap mode.rel f) (S : Finset (Expr ι)) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Nontrivial τ)
      (g : Tensor τ K →+* ℝ) (i : Expr ι → τ), MonotoneMap mode.rel g ∧
      (∀ x, g (place (i ∘ Expr.original) x) = f x) ∧
      ∀ a b t, Expr.along a b t ∈ S →
        wireDist g (i a) (i (.along a b t)) = (t:ℝ) * wireDist g (i a) (i b) ∧
        wireDist g (i (.along a b t)) (i b) = (1-(t:ℝ)) * wireDist g (i a) (i b) := by
  classical
  have all : ∃ s, (S : Set (Expr ι)) ⊆ s ∧ Stored (mode := mode) f s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, by simp, initial f hf⟩
    | insert c S _ ih =>
      obtain ⟨s, hs, ht⟩ := ih
      obtain ⟨u, hu, hc, hf⟩ := expand f c ht
      exact ⟨u, by rw [Finset.coe_insert]; exact Set.insert_subset hc (hs.trans hu), hf⟩
  obtain ⟨s, hs, _, _, τ, hτ, dτ, nτ, g, i, hg, hf, hseg⟩ := all
  exact ⟨τ, hτ, dτ, nτ, g, i, hg, hf, fun a b t hab => hseg a b t (hs hab)⟩

end Tensor
end
end ZilberPink.Spectrum

/-!
## Simultaneous geodesic identities

Finite sets of segment expressions index the approximations. In an
ultrafilter finer than the tail filter for inclusion, each expression
is eventually present. The limit keeps all prescribed prices and
segment equations.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {mode : OrderKind}
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Field K] [NumberField K] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap mode.rel f)
include hf

open Filter

omit hf in
private def dividesSegment (W : Config (Expr ι) → ℝ)
    (a b : Expr ι) (t : Set.Icc (0:ℝ) 1) : Prop :=
  W (Config.pair a (.along a b t)) = (t:ℝ) * W (Config.pair a b) ∧
  W (Config.pair (.along a b t) b) = (1-(t:ℝ)) * W (Config.pair a b)

private theorem finite_segments (S : Finset (Expr ι)) :
    ∃ (W : Config (Expr ι) → ℝ) (G : SpectralFamily K mode W),
      (∀ C, W C ∈ Set.Icc 0 1) ∧
      (∀ x, G.prices (Config.of Expr.original) x = Real.log (f x)) ∧
      ∀ a b t, Expr.along a b t ∈ S → dividesSegment W a b t := by
  obtain ⟨τ, fτ, dτ, nτ, g, i, hg, hi, hs⟩ := finite_expr f hf S
  letI := fτ
  letI := dτ
  letI := nτ
  obtain ⟨W, G, hW, hd, hv⟩ := realize_family g hg i
  refine ⟨W, G, hW, fun x => (hv _ x).trans (congrArg Real.log (hi x)), ?_⟩
  intro a b t ht
  simpa only [dividesSegment, hd] using hs a b t ht

theorem segment_family :
    ∃ (W : Config (Expr ι) → ℝ) (G : SpectralFamily K mode W),
      (∀ C, W C ∈ Set.Icc 0 1) ∧
      (∀ x, G.prices (Config.of Expr.original) x = Real.log (f x)) ∧
      ∀ (a b : Expr ι) (t : Set.Icc (0:ℝ) 1),
        W (Config.pair a (.along a b t)) = (t:ℝ) * W (Config.pair a b) ∧
        W (Config.pair (.along a b t) b) = (1-(t:ℝ)) * W (Config.pair a b) := by
  classical
  choose W F hW he hs using finite_segments f hf
  let U := Ultrafilter.of (atTop : Filter (Finset (Expr ι)))
  obtain ⟨V, G, hV, ht, hp⟩ := SpectralFamily.ultralimit U W F hW
  refine ⟨V, G, hV, ?_, ?_⟩
  · intro x
    exact tendsto_nhds_unique (hp _ x) (tendsto_const_nhds.congr' (.of_forall fun S => (he S x).symm))
  intro a b t
  have hm : ∀ᶠ S in (U : Filter (Finset (Expr ι))), dividesSegment (W S) a b t := by
    filter_upwards [(eventually_ge_atTop ({Expr.along a b t} : Finset _)).filter_mono
      (Ultrafilter.of_le _)] with S hS
    exact hs S a b t (hS (Finset.mem_singleton_self _))
  exact ⟨tendsto_nhds_unique (ht _) (((ht _).const_mul _).congr' (hm.mono fun S h => h.1.symm)),
    tendsto_nhds_unique (ht _) (((ht _).const_mul _).congr' (hm.mono fun S h => h.2.symm))⟩

end
end ZilberPink.Spectrum.Tensor
