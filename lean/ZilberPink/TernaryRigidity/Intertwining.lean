import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Basic
import ZilberPink.TernaryRigidity.Convergence

/-!
# Intertwiners on a finite-index kernel

Taking a common power defines a function on all completed loops.
Control of the connector corrections in the finite quotient lets us
transport the intertwining equations.
-/

namespace ZilberPink
open Function Set
variable {U T G : Type} [Group U] [Group T] [Group G]

variable [TopologicalSpace T] [IsTopologicalGroup T]

private theorem index_of_dense (p : U →* T) (hd : DenseRange p)
    (H : Subgroup U) [H.FiniteIndex] : (H.map p).topologicalClosure.FiniteIndex := by
  classical
  let L := (H.map p).topologicalClosure
  let f := fun i : U ⧸ H => p i.out
  let C := fun i : U ⧸ H => {z : T | (f i)⁻¹ * z ∈ L}
  have hc : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite fun i =>
    (H.map p).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)
  have hs : range p ⊆ ⋃ i, C i := by
    rintro _ ⟨w, rfl⟩
    let i : U ⧸ H := w
    have hi : i.out⁻¹*w ∈ H := QuotientGroup.eq.mp (Quotient.out_eq i)
    refine mem_iUnion.mpr ⟨i, subset_closure ?_⟩
    exact ⟨_, hi, by rw [map_mul, map_inv]⟩
  have hf : Surjective (fun i => (f i : T ⧸ L)) := by
    intro u
    obtain ⟨i, hi⟩ := mem_iUnion.mp (closure_minimal hs hc (hd u.out))
    exact ⟨i,(QuotientGroup.eq.mpr hi).trans (Quotient.out_eq u)⟩
  haveI := Finite.of_surjective _ hf
  exact Subgroup.finiteIndex_of_finite_quotient (H := L)

end ZilberPink

/-!
## Continuous functions on the completed loop group

Paired relations and their uniqueness use only continuity and triviality of
the centralizer on every finite-index subgroup. For convergence it suffices
that the twisted intertwiners can be chosen in a fixed compact set
-/

namespace ZilberPink.RiemannCover.LocalAction
open Filter Function Set PathCover Path.Homotopic.Quotient
open scoped Topology

noncomputable section

section
variable {U T G : Type} [Group U] [Group T] [Group G]

def RigidCentralizer (R : U → G) : Prop :=
  ∀ H : Subgroup U, H.FiniteIndex → ∀ v : G, (∀ g ∈ H, v * R g = R g * v) → v = 1

namespace RigidCentralizer

theorem of_comp {R : T → G} {p : U →* T} (h : RigidCentralizer (R ∘ p)) : RigidCentralizer R := by
  intro H hi v hv
  letI := hi
  have hc : (H.comap p).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := p.range)).relIndex_ne_zero
  exact h (H.comap p) hc v (fun u hu => hv _ hu)

variable [TopologicalSpace T] [IsTopologicalGroup T]

variable [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

theorem dense_comp {R : T → G} (h : RigidCentralizer R) (hc : Continuous R)
    (p : U →* T) (hd : DenseRange p) : RigidCentralizer (R ∘ p) := by
  intro H hi v hv
  letI := hi
  apply h (H.map p).topologicalClosure (index_of_dense p hd H) v
  refine closure_minimal ?_ (isClosed_eq (continuous_const.mul hc) (hc.mul continuous_const))
  rintro _ ⟨w, hw, rfl⟩
  exact hv _ hw

end RigidCentralizer
end

variable {P : Finset ℂ} {x y b : punctured P} {G : Type} [Group G]
variable (ρ : Completed b → G)

omit [Group G] in
def twist (σ : baseAut b) : Completed b → G := ρ ∘ profiniteAction b σ

omit [Group G] in
def along (p : Path x b) : Loops x → G := ρ ∘ changeCompleted p ∘ Trace.eta _

def IsPairedMap (p : Path x b) (t : Path y b) (q : MvPolynomial (Fin 2) ℂ) (u : G) : Prop :=
  ∀ g w, Paired q g w → u * along ρ p g = along ρ t w * u

section
variable {a d : punctured P} {q : MvPolynomial (Fin 2) ℂ} {s : Path x a} {t : Path y d}

omit [Group G] in
theorem along_eq (p : Path x b) (g : Loops x) : along ρ p g = ρ (Trace.eta _ (changeLoops p g)) :=
  congrArg ρ (Trace.completedMap_eta _ _)

omit [Group G] in
theorem along_path (p : Path a b) (k : Path x b) (h : mk k = mk (s.trans p)) (g : Loops x) :
    along ρ k g = along ρ p (changeLoops s g) := by
  rw [along_eq, along_eq, changeLoops_homotopy h, changeLoops_path]

variable {ρ} {k : Path x b} {l : Path y b} {p : Path a b} {r : Path d b} {u : G}

theorem IsPairedMap.move (hm : IsPairedMap ρ p r q u) (h : PairedPath q s t)
    (hk : mk k = mk (s.trans p)) (hl : mk l = mk (t.trans r)) :
    IsPairedMap ρ k l q u := by
  intro g f hf
  rw [along_path ρ p k hk, along_path ρ r l hl]
  exact hm _ _ (hf.move h)

end

variable [TopologicalSpace G]

def CompactTwists : Prop :=
  ∀ {x y : punctured P} (p : Path x b) (t : Path y b) (q : MvPolynomial (Fin 2) ℂ) (u : G),
    IsPairedMap ρ p t q u → ∃ C : Set G, IsCompact C ∧
      ∀ᶠ σ in fixing b, ∃ u' ∈ C, IsPairedMap (twist ρ σ) p t q u'

variable [IsTopologicalGroup G] [T2Space G]
variable {ρ} {p : Path x b} {t : Path y b} {q : MvPolynomial (Fin 2) ℂ} {u v : G}

theorem IsPairedMap.completed (hu : IsPairedMap ρ p t q u) (hc : Continuous ρ)
    {v : Completed x × Completed y} (hv : v ∈ ClosedPairs q x y) :
    u * ρ (changeCompleted p v.1) = ρ (changeCompleted t v.2) * u := by
  have hp : Continuous (fun v : Completed x × Completed y => ρ (changeCompleted p v.1)) :=
    hc.comp ((Trace.completedMap_continuous (changeLoops p)).comp continuous_fst)
  have ht : Continuous (fun v : Completed x × Completed y => ρ (changeCompleted t v.2)) :=
    hc.comp ((Trace.completedMap_continuous (changeLoops t)).comp continuous_snd)
  refine closure_minimal ?_ (isClosed_eq (continuous_const.mul hp) (ht.mul continuous_const)) hv
  rintro _ ⟨g, w, hw, rfl⟩
  exact hu g w hw

theorem centralizer_along (h : RigidCentralizer ρ) (hc : Continuous ρ) (γ : Path x b) :
    RigidCentralizer (along ρ γ) := by
  have hd := h.dense_comp hc (changeCompleted γ) (changeCompleted_surjective γ).denseRange
  exact hd.dense_comp (hc.comp (Trace.completedMap_continuous (changeLoops γ))) _ (Trace.dense_eta _)

theorem centralizer_twist (h : RigidCentralizer ρ) (hc : Continuous ρ) (σ : baseAut b) :
    RigidCentralizer (twist ρ σ) :=
  h.dense_comp hc (profiniteAction b σ).toMonoidHom (profiniteAction b σ).surjective.denseRange

theorem IsPairedMap.unique (hu : IsPairedMap ρ p t q u) (hv : IsPairedMap ρ p t q v)
    (hc : Continuous ρ) (hR : RigidCentralizer ρ) (h : DominantPair q x y) : u = v := by
  obtain ⟨H, hi, hh⟩ := h
  refine inv_mul_eq_one.mp (centralizer_along hR hc p H hi (u⁻¹*v) fun g hg => ?_)
  obtain ⟨w, hw⟩ := hh g hg
  apply mul_left_cancel (a := u)
  rw [←mul_assoc, mul_inv_cancel_left, hv _ _ hw,←mul_assoc, hu _ _ hw, mul_assoc, mul_inv_cancel_left]

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem tendsto_along_fixing (hc : Continuous ρ) (p : Path x b) (g : Loops x) :
    Tendsto (fun σ => along (twist ρ σ) p g) (fixing b) (𝓝 (along ρ p g)) :=
  hc.continuousAt.tendsto.comp (tendsto_action_fixing b (changeCompleted p (Trace.eta _ g)))

theorem IsPairedMap.tendsto (hu : IsPairedMap ρ p t q u)
    (ht : CompactTwists ρ) (hc : Continuous ρ) (hR : RigidCentralizer ρ) (h : DominantPair q x y)
    {f : baseAut b → G} (hf : ∀ᶠ σ in fixing b, IsPairedMap (twist ρ σ) p t q (f σ)) :
    Tendsto f (fixing b) (𝓝 u) := by
  obtain ⟨C, hC, hk⟩ := ht p t q u hu
  have he : ∀ᶠ σ in fixing b, f σ ∈ C := by
    filter_upwards [hf, hk] with σ hs ht
    obtain ⟨r, hr, hr'⟩ := ht
    rw [hs.unique hr' (hc.comp (continuous_profiniteAction b σ)) (centralizer_twist hR hc σ) h]
    exact hr
  refine hC.tendsto_nhds_of_unique_mapClusterPt he fun v _ hv => ?_
  obtain ⟨F, hF, hl⟩ := mapClusterPt_iff_ultrafilter.mp hv
  refine IsPairedMap.unique ?_ hu hc hR h
  intro g w hw
  have hp := (tendsto_along_fixing hc p g).mono_left hF
  have ht := (tendsto_along_fixing hc t w).mono_left hF
  apply tendsto_nhds_unique (hl.mul hp)
  exact (ht.mul hl).congr' ((hf.filter_mono hF).mono fun _ hi => (hi g w hw).symm)

theorem IsPairedMap.exists_tendsto (hu : IsPairedMap ρ p t q u)
    (ht : CompactTwists ρ) (hc : Continuous ρ) (hR : RigidCentralizer ρ) (h : DominantPair q x y) :
    ∃ f : baseAut b → G, Tendsto f (fixing b) (𝓝 u) ∧
      ∀ᶠ σ in fixing b, IsPairedMap (twist ρ σ) p t q (f σ) := by
  classical
  obtain ⟨C, _, hk⟩ := ht p t q u hu
  let f (σ : baseAut b) :=
    if ht : ∃ u, IsPairedMap (twist ρ σ) p t q u then ht.choose else u
  have hf : ∀ᶠ σ in fixing b, IsPairedMap (twist ρ σ) p t q (f σ) := by
    filter_upwards [hk] with σ hs
    obtain ⟨_, _, hr⟩ := hs
    have ht : ∃ u, IsPairedMap (twist ρ σ) p t q u := ⟨_, hr⟩
    simpa only [f, dif_pos ht] using ht.choose_spec
  exact ⟨f, hu.tendsto ht hc hR h hf, hf⟩

end
end ZilberPink.RiemannCover.LocalAction

/-!
## Controlling changes of mark in a finite quotient

Fixing the equations of a cover detecting the quotient and the points
over both marks makes the path correction act trivially on that cover.
The finite parameter set works simultaneously for all paths between the marks
-/

namespace ZilberPink.RiemannCover
open PathCover Trace Set Function Filter
open scoped Topology
open private fixed_poly from ZilberPink.TraceCorrespondence.Transfer
noncomputable section

variable {P : Finset ℂ} {x y b : punctured P} {n : ℕ}

theorem Model.sheet_parameters (M : Model P n) [ConnectedSpace M.Ω] (x : punctured P) :
    ∃ D : Finset ℂ, ∀ σ : baseAut x, (∀ c ∈ D, σ.val c = c) →
      ∃ e : M.Conjugate σ.val M, ∀ t : M.layer x, e.lift σ.property.1 t = t := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian M.F.ideal
  have he v : v ∈ range M.F.pos ↔ v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0 := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(M.π u).property, fun p hp => (M.F.in_ideal p).mp (hF ▸ Submodule.subset_span hp) u⟩
    rintro ⟨hv, hz⟩
    have hh : M.F.ideal ≤ RingHom.ker (MvPolynomial.eval v) := by
      rw [← hF, Submodule.span_le]
      exact hz
    exact M.F.realized ⟨v, fun _ hp => hh hp, (Energy.Characters.Equation.System.cut_ne_zero v).mpr hv⟩
  let E := F.biUnion fun p => p.coeffs
  have hB := finite_range (fun u : M.layer x × Fin (n+1) => M.F.pos u.1.val u.2)
  refine ⟨E ∪ hB.toFinset, fun σ hs => ?_⟩
  have hp (p : PrimeChart.Pol (n+1)) (h : p ∈ F) : p.map σ.val.toRingHom = p := by
    ext i
    rw [MvPolynomial.coeff_map]
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]
    exact hs _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, h, MvPolynomial.coeff_mem_coeffs i hi⟩))
  have hi v : σ.val ∘ v ∈ range M.F.pos ↔ v ∈ range M.F.pos := by
    rw [he, he]
    refine and_congr (σ.property.2 _).not.symm (forall₂_congr fun p hf => ?_)
    have hh := MvPolynomial.map_eval σ.val.toRingHom v p
    rw [hp p hf] at hh
    change MvPolynomial.eval (σ.val.toRingHom ∘ v) p = 0 ↔ _
    rw [← hh, map_eq_zero]
  have e : M.Conjugate σ.val M := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact (hi v).mpr hv
    intro v hv
    have h : σ.val ∘ (σ.val.symm ∘ v) = v := funext fun _ => σ.val.apply_symm_apply _
    exact ⟨_, (hi _).mp (h.symm ▸ hv), h⟩
  have ht (t : M.layer x) : e.lift σ.property.1 t = t := by
    apply Subtype.ext
    apply M.F.pos_inj
    change M.F.pos (e.map t.val) = _
    rw [e.pos]
    exact funext fun i => hs _ (Finset.mem_union_right _ (hB.mem_toFinset.mpr ⟨(t, i), rfl⟩))
  exact ⟨e, ht⟩

/-- A single conjugator for the change of mark on the entire completed group. -/
def Corrects (p : Path x b) (σ : baseAut b) (τ : baseAut x) (h : Completed b) : Prop :=
  ∀ a, profiniteAction b σ (changeCompleted p a) =
    h * changeCompleted p (profiniteAction x τ a) * h⁻¹

private theorem corrects_of_sheets (p : Path x b) (σ : baseAut b) (τ : baseAut x)
    (he : τ.val = σ.val) (M : Model P n)
    (hs : ∃ e : M.Conjugate σ.val M, ∀ t : M.layer b, e.lift σ.property.1 t = t)
    (ht : ∃ e : M.Conjugate τ.val M, ∀ t : M.layer x, e.lift τ.property.1 t = t) :
    ∃ h : Completed b, (∀ t : M.layer b, M.turn b h t = t) ∧ Corrects p σ τ h := by
  obtain ⟨σ, hσ⟩ := σ
  change τ.val = σ at he
  subst σ
  obtain ⟨e, hx⟩ := ht
  obtain ⟨_, hb⟩ := hs
  obtain ⟨h, hh⟩ := Substitution.exists_path_correction p τ hσ.1
  refine ⟨h, ?_, fun a => Substitution.Matches.unique (enough P) (matches_profiniteAction _ _ _) ?_⟩
  · intro t
    obtain ⟨u, rfl⟩ := M.travel_surjective p t
    have hu := hh _ M M e u
    rw [hx] at hu
    exact hu.trans (hb _)
  intro k A B d v
  obtain ⟨u, rfl⟩ := A.travel_surjective p v
  rw [←A.travel_turn,←hh k A B d,←hh k A B d, matches_profiniteAction x τ a k A B d,
    B.travel_turn,←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul, inv_mul_cancel_right]

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]

theorem eventually_connector (ρ : Completed b →* H) (hc : Continuous ρ) (x : punctured P) :
    ∀ᶠ σ in fixing b, ∃ τ : baseAut x, τ.val = σ.val ∧
      ∀ p : Path x b, ∃ h : Completed b, ρ h = 1 ∧ Corrects p σ τ h := by
  have hU : {a | ρ a = 1} ∈ 𝓝 (1 : Completed b) :=
    hc.continuousAt.eventually ((isOpen_discrete {1}).eventually_mem (map_one ρ))
  obtain ⟨n, M, t, _, hm, he⟩ := exists_turn_nbhd 1 hU
  letI := hm
  have detect (a : Completed b) (ha : M.turn b a t = t) : ρ a = 1 := by
    have hu := (M.continuous_turn b t).continuousAt.eventually ((isOpen_discrete {t}).eventually_mem ha)
    have hv := hc.continuousAt.eventually ((isOpen_discrete {ρ a}).eventually_mem rfl)
    obtain ⟨_,⟨hu, hv⟩,⟨g, rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta (Loops b) a) _ (hu.and hv)
    change M.turn b (eta _ g) t = t at hu
    exact hv.symm.trans (he g (by simpa [M.turn_eta] using hu))
  obtain ⟨D, hD⟩ := M.sheet_parameters b
  obtain ⟨E, hE⟩ := M.sheet_parameters x
  refine ⟨insert x.val (D ∪ E), fun σ h => ?_⟩
  let τ : baseAut x := ⟨σ.val, h _ (Finset.mem_insert_self ..), σ.property.2⟩
  have hs := hD σ fun _ hi => h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
  have ht := hE τ fun _ hi => h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
  refine ⟨τ, rfl, fun p => ?_⟩
  obtain ⟨a, ha, hp⟩ := corrects_of_sheets p σ τ rfl M hs ht
  exact ⟨a, detect a (ha t), hp⟩

/-- Both conjugators lie in the prescribed kernel. The input pair can vary freely. -/
theorem eventually_pair_connectors (ρ : Completed b →* H) (hc : Continuous ρ)
    (p : Path x b) (t : Path y b) (q : MvPolynomial (Fin 2) ℂ) :
    ∀ᶠ σ in fixing b, ∃ v w : Completed b, ρ v = 1 ∧ ρ w = 1 ∧
      ∀ a ∈ ClosedPairs q x y, ∃ c ∈ ClosedPairs q x y,
        profiniteAction b σ (changeCompleted p a.1) = v * changeCompleted p c.1 * v⁻¹ ∧
        profiniteAction b σ (changeCompleted t a.2) = w * changeCompleted t c.2 * w⁻¹ := by
  have hq : ∀ᶠ σ in fixing b, q.map σ.val.toRingHom = q := ⟨q.coeffs, fun _ h => fixed_poly h⟩
  filter_upwards [eventually_connector ρ hc x, eventually_connector ρ hc y, hq] with σ hx hy hq
  obtain ⟨τ, hτ, hp⟩ := hx
  obtain ⟨ν, hν, ht⟩ := hy
  obtain ⟨v, hv, he⟩ := hp p
  obtain ⟨w, hw, hf⟩ := ht t
  exact ⟨v, w, hv, hw, fun a ha =>
    ⟨_, paired_invariant q τ ν (hτ.trans hν.symm) (by rwa [hτ]) ha, he _, hf _⟩⟩

end
end ZilberPink.RiemannCover

/-!
## Paired loops in prescribed fibers of a finite quotient

After removing the two connector corrections, each completed pair belongs
to the closure of ordinary pairs with exactly the prescribed images.
Taking both images to be the identity restricts the argument to the kernel
-/

namespace ZilberPink.RiemannCover
open PathCover Trace Set Filter
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {x y b : punctured P} {H : Type} [Group H]
  (π : Completed b →* H) (p : Path x b) (t : Path y b) (q : MvPolynomial (Fin 2) ℂ)

def pairsOver (k l : H) : Set (Completed x × Completed y) :=
  closure {a | ∃ g w, Paired q g w ∧ along π p g = k ∧ along π t w = l ∧ a = (eta _ g, eta _ w)}

variable [TopologicalSpace H] [DiscreteTopology H]

theorem mem_pairsOver (hc : Continuous π) {a : Completed x × Completed y} {k l : H}
    (ha : a ∈ ClosedPairs q x y) (hx : π (changeCompleted p a.1) = k)
    (hy : π (changeCompleted t a.2) = l) : a ∈ pairsOver π p t q k l := by
  have hp : Continuous (fun a : Completed x × Completed y => π (changeCompleted p a.1)) :=
    hc.comp ((completedMap_continuous (changeLoops p)).comp continuous_fst)
  have ht : Continuous (fun a : Completed x × Completed y => π (changeCompleted t a.2)) :=
    hc.comp ((completedMap_continuous (changeLoops t)).comp continuous_snd)
  have hv := hp.continuousAt.eventually ((isOpen_discrete {k}).eventually_mem hx)
  have hw := ht.continuousAt.eventually ((isOpen_discrete {l}).eventually_mem hy)
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨_,⟨hu, hv, hw⟩, g, w, hgw, rfl⟩ := mem_closure_iff_nhds.mp ha _ (inter_mem hU (hv.and hw))
  exact ⟨_, hu, g, w, hgw, hv, hw, rfl⟩

theorem eventually_pair_quotient [Finite H] (hc : Continuous π) :
    ∀ᶠ σ in fixing b, ∃ v w : Completed b, π v = 1 ∧ π w = 1 ∧
      ∀ a ∈ ClosedPairs q x y,
        ∃ c ∈ pairsOver π p t q (π (changeCompleted p a.1)) (π (changeCompleted t a.2)),
          profiniteAction b σ (changeCompleted p a.1) = v * changeCompleted p c.1 * v⁻¹ ∧
          profiniteAction b σ (changeCompleted t a.2) = w * changeCompleted t c.2 * w⁻¹ := by
  have hi : ∀ᶠ σ in fixing b, ∀ a, π (profiniteAction b σ a) = π a := probe_parameters π hc
  filter_upwards [eventually_pair_connectors π hc p t q, hi] with σ hh hi
  obtain ⟨v, w, hv, hw, hh⟩ := hh
  refine ⟨v, w, hv, hw, fun a ha => ?_⟩
  obtain ⟨c, hc', hx, hy⟩ := hh a ha
  refine ⟨c, mem_pairsOver π p t q hc hc' ?_ ?_, hx, hy⟩
  · simpa only [hi, map_mul, map_inv, hv, one_mul, inv_one, mul_one] using congrArg π hx.symm
  · simpa only [hi, map_mul, map_inv, hw, one_mul, inv_one, mul_one] using congrArg π hy.symm

end
end ZilberPink.RiemannCover

/-!
## Twisting a representation of a permutation kernel

A common power takes every completed loop into the kernel. The resulting
function intertwines conjugation by kernel elements, which suffices because
both connector corrections can be chosen there
-/

namespace ZilberPink.RiemannCover.LocalAction

open Filter Set PathCover
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {b x y : punctured P} {H G : Type} [Group H] [Group G]
    (π : Completed b →* H) (ρ : π.ker →* G) (M : ℕ) (hM : ∀ a, π (a^M) = 1)

theorem card_power [Finite H] (a : Completed b) : π (a ^ Nat.card H) = 1 := by
  rw [map_pow, pow_card_eq_one']

def powered (a : Completed b) : G := ρ ⟨a^M, hM a⟩

theorem powered_ker (v : π.ker) : powered π ρ M hM v.val = (ρ v)^M := by
  exact map_pow ρ v M

theorem rigid_powered_of_ker (hr : RigidCentralizer (fun v => (ρ v)^M)) :
    RigidCentralizer (powered π ρ M hM) := by
  apply RigidCentralizer.of_comp (p := π.ker.subtype)
  rwa [show powered π ρ M hM ∘ π.ker.subtype = (fun v => (ρ v)^M) from
    funext (powered_ker π ρ M hM)]

theorem powered_conj (v : π.ker) (a : Completed b) :
    powered π ρ M hM (v.val*a*v.val⁻¹) = ρ v * powered π ρ M hM a * (ρ v)⁻¹ := by
  let k (a : Completed b) : π.ker := ⟨a^M, hM a⟩
  have he : k (v.val*a*v.val⁻¹) = v * k a * v⁻¹ :=
    Subtype.ext (map_pow (MulAut.conj v.val) a M).symm
  change ρ (k _) = ρ v * ρ (k a) * (ρ v)⁻¹
  rw [he, map_mul, map_mul, map_inv]

variable [TopologicalSpace G]

theorem powered_continuous (hc : Continuous ρ) : Continuous (powered π ρ M hM) :=
  hc.comp ((continuous_id.pow M).subtype_mk hM)

variable [IsTopologicalGroup G] [T2Space G] [TopologicalSpace H] [DiscreteTopology H]

/-- Only the conjugation law is needed. There is no multiplication law on the full group. -/
theorem IsPairedMap.kernel_twist {f : Completed b → G} {p : Path x b} {t : Path y b}
    {q : MvPolynomial (Fin 2) ℂ} {u : G} (hu : IsPairedMap f p t q u)
    (hc : Continuous f) (hπ : Continuous π)
    (he : ∀ (v : π.ker) a, f (v.val*a*v.val⁻¹) = ρ v * f a * (ρ v)⁻¹) :
    ∀ᶠ σ in fixing b, ∃ v w : π.ker, IsPairedMap (twist f σ) p t q (ρ w * u * (ρ v)⁻¹) := by
  filter_upwards [eventually_pair_connectors π hπ p t q] with σ hσ
  obtain ⟨v, w, hv, hw, h⟩ := hσ
  let V : π.ker := ⟨v, hv⟩
  let W : π.ker := ⟨w, hw⟩
  refine ⟨V, W, fun i j hij => ?_⟩
  obtain ⟨c, hc', hi, hj⟩ := h (Trace.eta _ i, Trace.eta _ j) (subset_closure ⟨i, j, hij, rfl⟩)
  change (ρ W * u * (ρ V)⁻¹) * f (profiniteAction b σ (changeCompleted p (Trace.eta _ i))) =
    f (profiniteAction b σ (changeCompleted t (Trace.eta _ j))) * (ρ W * u * (ρ V)⁻¹)
  rw [hi, hj, he V, he W]
  simp only [mul_assoc, inv_mul_cancel_left]
  simpa only [mul_assoc] using congrArg (fun a => ρ W * a * (ρ V)⁻¹) (hu.completed hc hc')

theorem compactTwists_of_kernel {f : Completed b → G} (hc : Continuous f) (hπ : Continuous π)
    (hρ : Continuous ρ) (he : ∀ (v : π.ker) a, f (v.val*a*v.val⁻¹) = ρ v * f a * (ρ v)⁻¹) :
    CompactTwists f := by
  intro x y p t q u hu
  have hK : IsClosed (π.ker : Set (Completed b)) := isClosed_eq hπ continuous_const
  letI : CompactSpace π.ker := isCompact_iff_compactSpace.mp hK.isCompact
  let k : π.ker × π.ker → G := fun z => ρ z.2 * u * (ρ z.1)⁻¹
  have hk : Continuous k := ((hρ.comp continuous_snd).mul continuous_const).mul (hρ.comp continuous_fst).inv
  refine ⟨range k, isCompact_range hk, ?_⟩
  filter_upwards [hu.kernel_twist π ρ hc hπ he] with σ hσ
  obtain ⟨v, w, hw⟩ := hσ
  exact ⟨_,⟨(v, w), rfl⟩, hw⟩

theorem powered_twists (hπ : Continuous π) (hρ : Continuous ρ) :
    CompactTwists (powered π ρ M hM) :=
  compactTwists_of_kernel π ρ (powered_continuous π ρ M hM hρ) hπ hρ (powered_conj π ρ M hM)

end
end ZilberPink.RiemannCover.LocalAction
