import ZilberPink.AABGeneric
import ZilberPink.TernaryRigidity.Convergence
import ZilberPink.TernaryRigidity.Intertwining
import ZilberPink.TernaryRigidity.Paths

/-!
# Paired analytic germs

Two walks with the same endpoints in a network of germs give the same
intertwiner when the centralizer is trivial on finite-index subgroups.
-/

/-!
## Transport inside an analytic branch

Paths avoid the zeros of the vertical partial derivative. On a finite
network one may avoid all such zeros simultaneously near an ordinary
parameter of its first projection
-/

namespace ZilberPink
open MvPolynomial PathCover Coordinates Set Filter
open scoped Topology
noncomputable section

private theorem analytic_eval_pair {f g : ℂ → ℂ} {x : ℂ} (q : PlaneBranch.Poly)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t => eval ![f t, g t] q) x := by
  apply AnalyticAt.aeval_mvPolynomial (f := fun t => ![f t, g t])
  intro j
  fin_cases j
  · exact hf
  · exact hg

private theorem joined_nonzero {D : Set ℂ} (ho : IsOpen D) (hc : Convex ℝ D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) {a b : ℂ}
    (ha : a ∈ D) (hb : b ∈ D) (hfa : f a ≠ 0) (hfb : f b ≠ 0) :
    JoinedIn {t ∈ D | f t ≠ 0} a b := by
  let p : Vec 1 → ℂ := fun u => u 0
  let B := p ⁻¹' D
  have hB : IsOpen B := ho.preimage (continuous_apply _)
  have hC : Convex ℝ B := hc.linear_preimage (LinearMap.proj 0 : Vec 1 →ₗ[ℝ] ℂ)
  have hF : AnalyticOnNhd ℂ (f ∘ p) B := fun x hx =>
    (hf _ hx).comp (analyticAt_pi_iff.mp analyticAt_id 0)
  let U := B ∩ (f ∘ p) ⁻¹' {0}ᶜ
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton
  have h := pathConnected_analytic_open hB hC hF ⟨fun _ => a, ha, hfa⟩ hU (fun _ hx hn => ⟨hx, hn⟩)
  obtain ⟨γ, hγ⟩ := h.joinedIn (fun _ => a) ⟨ha, ha, hfa⟩ (fun _ => b) ⟨hb, hb, hfb⟩
  exact ⟨γ.map (continuous_apply 0), fun t => (hγ t).2⟩

/-- Connect two regular points by a paired path on this very graph. -/
theorem RiemannCover.paired_disk {P : Finset ℂ} {q : PlaneBranch.Poly}
    {D : Set ℂ} (ho : IsOpen D) (hc : Convex ℝ D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hD : D ⊆ punctured P) (hF : MapsTo f D (punctured P)) (hq : ∀ t ∈ D, eval ![t, f t] q = 0)
    {x y a d : punctured P} (hx : x.val ∈ D) (hy : f x.val = y.val)
    (ha : a.val ∈ D) (hd : f a.val = d.val)
    (hxy : eval ![x.val, y.val] (pderiv 1 q) ≠ 0) (had : eval ![a.val, d.val] (pderiv 1 q) ≠ 0) :
    ∃ (s : Path x a) (t : Path y d), PairedPath q s t ∧ ∀ r, (s r).val ∈ D ∧ (t r).val = f (s r).val := by
  let g := fun t => eval ![t, f t] (pderiv 1 q)
  have hg : AnalyticOnNhd ℂ g D := fun z hz => analytic_eval_pair _ analyticAt_id (hf z hz)
  obtain ⟨γ, hγ⟩ := joined_nonzero ho hc hg hx ha (by simpa only [g, hy] using hxy) (by simpa only [g, hd] using had)
  let s : Path x a :=
    { toFun := fun r => ⟨γ r, hD (hγ r).1⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let t : Path y d :=
    { toFun := fun r => ⟨f (γ r), hF (hγ r).1⟩
      continuous_toFun := (hf.continuousOn.comp_continuous γ.continuous (fun r => (hγ r).1)).subtype_mk _
      source' := Subtype.ext ((congrArg f γ.source).trans hy)
      target' := Subtype.ext ((congrArg f γ.target).trans hd) }
  exact ⟨s, t, fun r => ⟨hq _ (hγ r).1,(hγ r).2⟩, fun r => ⟨(hγ r).1, rfl⟩⟩

end
end ZilberPink

/-!
## Coherent connectors on a convex patch
-/

namespace ZilberPink.RiemannCover
open PathCover Path.Homotopic.Quotient Set Topology
noncomputable section
variable {P : Finset ℂ} {b : punctured P}

def CoherentOn (p : ∀ x : punctured P, Path x b) (W : Set ℂ) : Prop :=
  ∀ (x y : punctured P) (s : Path x y), (∀ t, (s t).val ∈ W) → mk (p x) = mk (s.trans (p y))

theorem exists_coherentOn {W : Set ℂ} (hc : Convex ℝ W) (hw : W ⊆ punctured P)
    {x₀ : punctured P} (hx : x₀.val ∈ W) (p₀ : Path x₀ b) :
    ∃ p : ∀ x : punctured P, Path x b, CoherentOn p W ∧ mk (p x₀) = mk p₀ := by
  classical
  let U : Set (punctured P) := Subtype.val ⁻¹' W
  have hs : IsSimplyConnected U := by
    apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    have he : Subtype.val '' U = W := Subset.antisymm (image_preimage_subset ..) fun t ht => ⟨⟨t, hw ht⟩, ht, rfl⟩
    rw [he]
    haveI : ContractibleSpace W := hc.contractibleSpace ⟨_, hx⟩
    exact inferInstanceAs (SimplyConnectedSpace W)
  haveI := pathConnected_punctured P
  let c (x : punctured P) := if h : x ∈ U then (hs.isPathConnected.joinedIn _ h x₀ hx).somePath
    else PathConnectedSpace.somePath x x₀
  have he (x : punctured P) (h : x ∈ U) : range (c x) ⊆ U := by
    simp only [c, dif_pos h]
    rintro _ ⟨t, rfl⟩
    exact JoinedIn.somePath_mem _ t
  refine ⟨fun x => (c x).trans p₀, ?_, ?_⟩
  · intro x y s h
    have h₁ : range s ⊆ U := by rintro _ ⟨t, rfl⟩; exact h t
    have h₂ : mk (c x) = mk (s.trans (c y)) := by
      apply eq_of_range hs _ _ (he x (h₁ ⟨0, s.source⟩))
      rw [Path.trans_range]
      exact union_subset h₁ (he y (h₁ ⟨1, s.target⟩))
    simp only [mk_trans, h₂, trans_assoc]
  have h₃ : mk (c x₀) = mk (Path.refl x₀) :=
    eq_of_range hs _ _ (he x₀ hx) (by rintro _ ⟨t, rfl⟩; exact hx)
  rw [mk_trans, h₃, mk_refl, refl_trans]

end
end ZilberPink.RiemannCover

namespace ZilberPink.RiemannCover
open Set Filter MvPolynomial PathCover PlaneBranch Coordinates AffineLine
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {b : punctured P} {G : Type} [Group G]
    {ρ : Completed b →* G} {p : ∀ x : punctured P, Path x b} {D W : Set ℂ}
    {f : ℂ → ℂ} {q : Poly} {u : G}

theorem dominant_in (ho : IsOpen D) (hn : D.Nonempty)
    (hq : ∀ r ∈ D, r ∉ P ∧ f r ∉ P ∧ eval ![r, f r] q = 0)
    (hs : ∀ r ∈ D, ∀ᶠ t in 𝓝[≠] r, eval ![t, f t] (pderiv 1 q) ≠ 0) :
    ∃ x y : punctured P, x.val ∈ D ∧ y.val = f x.val ∧
      eval ![x.val, y.val] (pderiv 1 q) ≠ 0 ∧ DominantPair q x y := by
  classical
  obtain ⟨r, hr⟩ := hn
  let N : Network 2 Unit := ⟨fun _ => 0, fun _ => 1, fun _ => q⟩
  let a (t : ℂ) : Space P := if h : t ∉ P then of t h else of r (hq r hr).1
  have ha (t) (ht : t ∉ P) : AffineLine.coord (a t) = t := by simp [a, ht]
  let y (t : ℂ) := ![a (r+t), a (f (r+t))]
  have hm : Tendsto (fun t : ℂ => r+t) (𝓝[≠] 0) (𝓝[≠] r) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add r).tendsto_nhdsNE one_ne_zero
  have hv : ∀ᶠ t in 𝓝[≠] (0 : ℂ), r+t ∈ D ∧ AffineLine.coord (y t 0) = r+t ∧
      AffineLine.coord (y t 1) = f (r+t) ∧ N.Good (y t) := by
    filter_upwards [hm.eventually (nhdsWithin_le_nhds (ho.mem_nhds hr)), hm.eventually (hs r hr)] with t ht hd
    obtain ⟨hx, hy, he⟩ := hq _ ht
    have h₁ : AffineLine.coord (y t 0) = r+t := ha _ hx
    have h₂ : AffineLine.coord (y t 1) = f (r+t) := ha _ hy
    refine ⟨ht, h₁, h₂, fun _ => ?_⟩
    simpa only [N, h₁, h₂] using And.intro he hd
  obtain ⟨t,⟨hg, H, hi, hl⟩, ht, h₁, h₂, _⟩ :=
    ((N.frequent_lifts (hv.mono fun _ h => h.2.1) (hv.mono fun _ h => h.2.2.2).frequently).and_eventually hv).exists
  refine ⟨planePoint (y t 0), planePoint (y t 1), ?_, ?_,(hg ()).2, H, hi, ?_⟩
  · change AffineLine.coord (y t 0) ∈ D
    rwa [h₁]
  · exact h₂.trans (congrArg f h₁.symm)
  intro g h
  obtain ⟨w, hw, hw'⟩ := hl g h
  refine ⟨w 1, ?_⟩
  rw [← hw]
  exact hw' ()

end
end ZilberPink.RiemannCover

/-!
## Analytic graphs intertwining a function on the completed group
-/

namespace ZilberPink.RiemannCover.LocalAction
open Set Filter Function MvPolynomial PathCover PlaneBranch
open Coordinates Coordinates.AffineLine
local notation "cl" => Path.Homotopic.Quotient.mk
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {b : punctured P} {G : Type} [Group G]

structure IntertwinesOn (ρ : Completed b → G) (p : ∀ x : punctured P, Path x b)
    (D : Set ℂ) (f : ℂ → ℂ) (u : G) : Prop where
  analytic : AnalyticOnNhd ℂ f D
  exists_eqn : ∃ q : Poly, (∀ t ∈ D, t ∉ P ∧ f t ∉ P ∧ eval ![t, f t] q = 0) ∧
    (∀ t ∈ D, ∀ᶠ z in 𝓝[≠] t, eval ![z, f z] (pderiv 1 q) ≠ 0) ∧
    ∀ x y : punctured P, x.val ∈ D → y.val = f x.val → eval ![x.val, y.val] (pderiv 1 q) ≠ 0 →
      IsPairedMap ρ (p x) (p y) q u

namespace IntertwinesOn
variable {ρ : Completed b → G} {p : ∀ x : punctured P, Path x b} {D : Set ℂ}
    {f : ℂ → ℂ} {u : G} {t : ℂ}

theorem punctures (F : IntertwinesOn ρ p D f u) (ht : t ∈ D) : t ∉ P ∧ f t ∉ P := by
  obtain ⟨q, h, _⟩ := F.exists_eqn
  exact ⟨(h t ht).1,(h t ht).2.1⟩

def Edge (ρ : Completed b → G) (p : ∀ x : punctured P, Path x b) (t : ℂ)
    (z w : ℂ → ℂ) (u : G) : Prop :=
  ∃ q : Poly, ∀ᶠ r in 𝓝[≠] t, z r ∉ P ∧ w r ∉ P ∧
    eval ![z r, w r] q = 0 ∧ eval ![z r, w r] (pderiv 1 q) ≠ 0 ∧
    ∀ x y : punctured P, x.val = z r → y.val = w r → IsPairedMap ρ (p x) (p y) q u

theorem edge (F : IntertwinesOn ρ p D f u) (ho : IsOpen D) {z w : ℂ → ℂ}
    (hz : z t ∈ D) (hd : Tendsto z (𝓝[≠] t) (𝓝[≠] (z t))) (he : w =ᶠ[𝓝 t] f ∘ z) :
    Edge ρ p t z w u := by
  obtain ⟨q, hq, hs, hm⟩ := F.exists_eqn
  refine ⟨q, ?_⟩
  filter_upwards [hd.eventually (nhdsWithin_le_nhds (ho.mem_nhds hz)), hd.eventually (hs _ hz),
    he.filter_mono nhdsWithin_le_nhds] with r hr hn he
  change w r = f (z r) at he
  rw [he]
  obtain ⟨ha, hb, hc⟩ := hq _ hr
  exact ⟨ha, hb, hc, hn, fun x y hx hy => hm x y (hx.symm ▸ hr) (by rw [hx, hy]) (by rwa [hx, hy])⟩

theorem Edge.repoint {p' : ∀ x : punctured P, Path x b} {z w : ℂ → ℂ} (h : Edge ρ p' t z w u)
    (he : ∀ᶠ r in 𝓝[≠] t, ∀ x y : punctured P, x.val = z r → y.val = w r →
      cl (p x) = cl (p' x) ∧ cl (p y) = cl (p' y)) : Edge ρ p t z w u := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  filter_upwards [hq, he] with r hh he
  obtain ⟨hx, hy, heq, hd, hp⟩ := hh
  refine ⟨hx, hy, heq, hd, fun x y ha hb i j hij => ?_⟩
  obtain ⟨hx', hy'⟩ := he x y ha hb
  rw [along_eq, along_eq, changeLoops_homotopy hx', changeLoops_homotopy hy']
  simpa only [along_eq] using hp x y ha hb i j hij

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Compare two walks in a finite network of germs. The initial germ
is the parameter itself. Edges may have unrelated equations. -/
theorem Edge.same_transport (h : RigidCentralizer ρ) (hc : Continuous ρ)
    {m : ℕ} {E : Type} [Finite E] (src dst : E → Fin m) (S : E → G) (z : Fin m → ℂ → ℂ)
    {i j : Fin m} {v : G} (ht : t ∉ P) (hi : z i = id)
    (he : ∀ k, Edge ρ p t (z (src k)) (z (dst k)) (S k))
    (hu : ∀ q, Network.Walk ⟨src, dst, q⟩ S i j u)
    (hv : ∀ q, Network.Walk ⟨src, dst, q⟩ S i j v) : u = v := by
  classical
  choose q hq using he
  let N : Network m E := ⟨src, dst, q⟩
  let a (r : ℂ) : punctured P := if h : r ∉ P then ⟨r, h⟩ else b
  have ha {r : ℂ} (hr : r ∉ P) : (a r).val = r := by simp [a, hr]
  let y (r : ℂ) (j : Fin m) := mark (a (z j (t+r)))
  have hm : Tendsto (fun r : ℂ => t+r) (𝓝[≠] 0) (𝓝[≠] t) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add t).tendsto_nhdsNE one_ne_zero
  have h₀ : ∀ᶠ r in 𝓝[≠] (0 : ℂ), AffineLine.coord (y r i) = t+r := by
    filter_upwards [hm.eventually (nhdsWithin_le_nhds (P.finite_toSet.isClosed.isOpen_compl.mem_nhds ht))] with r hr
    change (a (z i (t+r))).val = _
    rw [hi, id_eq, ha hr]
  have h₁ : ∀ᶠ r in 𝓝[≠] (0 : ℂ), N.Good (y r) ∧
      ∀ k, IsPairedMap ρ (p (planePoint (y r (src k)))) (p (planePoint (y r (dst k)))) (q k) (S k) := by
    filter_upwards [hm.eventually (eventually_all.mpr hq)] with r hr
    constructor
    · intro k
      obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hr k
      have h₅ : AffineLine.coord (y r (N.src k)) = _ := ha h₁
      have h₆ : AffineLine.coord (y r (N.dst k)) = _ := ha h₂
      rw [h₅, h₆]
      exact ⟨h₃, h₄⟩
    intro k
    obtain ⟨h₁, h₂, _, _, h₃⟩ := hr k
    exact h₃ _ _ (ha h₁) (ha h₂)
  obtain ⟨r,⟨_, hl⟩, _, hp⟩ := ((N.frequent_lifts h₀ (h₁.mono fun _ hh => hh.1).frequently).and_eventually h₁).exists
  obtain ⟨H, hH, hL⟩ := hl
  apply inv_mul_eq_one.mp
  refine centralizer_along h hc (p (planePoint (y r i))) H hH (u⁻¹*v) fun g hg => ?_
  obtain ⟨w, rfl, he⟩ := hL g hg
  exact ((hv q).trans (hu q).symm).intertwine
    (fun j => along ρ (p (planePoint (y r j))) (w j)) (fun k => hp k _ _ (he k))

end IntertwinesOn
end
end ZilberPink.RiemannCover.LocalAction

namespace ZilberPink.RiemannCover.LocalAction.IntertwinesOn
open Set Function Filter PathCover PlaneBranch
open scoped Topology
local notation "cl" => Path.Homotopic.Quotient.mk
noncomputable section

variable {P : Finset ℂ} {b : punctured P} {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ρ : Completed b → G}
    {p p' : ∀ x : punctured P, Path x b} {D D' : Set ℂ}
    {f g h : ℂ → ℂ} {u v w : G} {t : ℂ}

theorem agree (F : IntertwinesOn ρ p D f u) (H : IntertwinesOn ρ p' D' g v)
    (hr : RigidCentralizer ρ) (hc : Continuous ρ) (ho : IsOpen D) (ho' : IsOpen D')
    (ht : t ∈ D) (ht' : t ∈ D') (he : f =ᶠ[𝓝 t] g)
    (hp : ∀ᶠ r in 𝓝[≠] t, ∀ x y : punctured P, x.val = r → y.val = f r →
      cl (p x) = cl (p' x) ∧ cl (p y) = cl (p' y)) : u = v := by
  let z : Fin 2 → ℂ → ℂ := ![id, f]
  refine Edge.same_transport hr hc (p := p) (fun _ : Fin 2 => 0) (fun _ => 1)
    ![u, v] z (i := 0) (j := 1) (F.punctures ht).1 rfl ?_ ?_ ?_
  · intro k
    fin_cases k
    · exact F.edge ho ht tendsto_id .rfl
    · exact Edge.repoint (H.edge ho' ht' tendsto_id he) hp
  · exact fun q => .step 0
  · exact fun q => .step 1

theorem involution (F : IntertwinesOn ρ p D f u) (hr : RigidCentralizer ρ) (hc : Continuous ρ)
    (ho : IsOpen D) (ht : t ∈ D) (hf : f t ∈ D) (hd : deriv f t ≠ 0)
    (he : f ∘ f =ᶠ[𝓝 t] id) : u*u = 1 := by
  let z : Fin 2 → ℂ → ℂ := ![id, f]
  refine Edge.same_transport hr hc (p := p) id ![1, 0] (fun _ => u)
    z (i := 0) (j := 0) (F.punctures ht).1 rfl ?_ ?_ ?_
  · intro k
    fin_cases k
    · exact F.edge ho ht tendsto_id .rfl
    · exact F.edge ho hf ((F.analytic t ht).differentiableAt.hasDerivAt.tendsto_nhdsNE hd) he.symm
  · exact fun q => .trans (.step 0) (.step 1)
  · exact fun q => .refl 0

/-- The last edges need no derivative bound on their outputs. -/
theorem triple (F : IntertwinesOn ρ p D f u) (J : IntertwinesOn ρ p D g v) (H : IntertwinesOn ρ p D h w)
    (hr : RigidCentralizer ρ) (hc : Continuous ρ) (ho : IsOpen D)
    (ht : t ∈ D) (hf : f t ∈ D) (hh : h t ∈ D) (hgf : g (f t) ∈ D) (hgh : g (h t) ∈ D)
    (df : deriv f t ≠ 0) (dh : deriv h t ≠ 0) (dgf : deriv g (f t) ≠ 0) (dgh : deriv g (h t) ≠ 0)
    (he : f ∘ g ∘ h =ᶠ[𝓝 t] h ∘ g ∘ f) : u*v*w = w*v*u := by
  let z : Fin 6 → ℂ → ℂ := ![id, h, g ∘ h, f ∘ g ∘ h, f, g ∘ f]
  have a := (F.analytic t ht).differentiableAt.hasDerivAt.tendsto_nhdsNE df
  have b' := (H.analytic t ht).differentiableAt.hasDerivAt.tendsto_nhdsNE dh
  have c := (J.analytic _ hf).differentiableAt.hasDerivAt.tendsto_nhdsNE dgf
  have d := (J.analytic _ hh).differentiableAt.hasDerivAt.tendsto_nhdsNE dgh
  refine Edge.same_transport hr hc (p := p) ![0, 1, 2, 0, 4, 5] ![1, 2, 3, 4, 5, 3]
    ![w, v, u, u, v, w] z (i := 0) (j := 3) (F.punctures ht).1 rfl ?_ ?_ ?_
  · intro k
    fin_cases k
    · exact H.edge ho ht tendsto_id .rfl
    · exact J.edge ho hh b' .rfl
    · exact F.edge ho hgh (d.comp b') .rfl
    · exact F.edge ho ht tendsto_id .rfl
    · exact J.edge ho hf a .rfl
    · exact H.edge ho hgf (c.comp a) he
  · exact fun q => .trans (.step 0) (.trans (.step 1) (.step 2))
  · exact fun q => .trans (.step 3) (.trans (.step 4) (.step 5))

end
end ZilberPink.RiemannCover.LocalAction.IntertwinesOn

namespace ZilberPink.RiemannCover.LocalAction
open Set Filter MvPolynomial PathCover PlaneBranch Coordinates AffineLine
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {b : punctured P} {G : Type} [Group G]
    {ρ : Completed b → G} {p : ∀ x : punctured P, Path x b} {D W : Set ℂ}
    {f : ℂ → ℂ} {q : Poly} {u : G}

theorem IntertwinesOn.of_mark (ho : IsOpen D) (hd : Convex ℝ D) (hf : AnalyticOnNhd ℂ f D)
    (hw : D ⊆ W) (hfw : MapsTo f D W) (hp : CoherentOn p W)
    (hq : ∀ r ∈ D, r ∉ P ∧ f r ∉ P ∧ eval ![r, f r] q = 0)
    (hs : ∀ r ∈ D, ∀ᶠ t in 𝓝[≠] r, eval ![t, f t] (pderiv 1 q) ≠ 0)
    {x y : punctured P} (hx : x.val ∈ D) (hy : y.val = f x.val)
    (hxy : eval ![x.val, y.val] (pderiv 1 q) ≠ 0) (hu : IsPairedMap ρ (p x) (p y) q u) :
    IntertwinesOn ρ p D f u := by
  refine ⟨hf, q, hq, hs, fun a d ha he ha' => ?_⟩
  obtain ⟨s, t, hst, ht⟩ := paired_disk ho hd hf (fun _ h => (hq _ h).1)
    (fun _ h => (hq _ h).2.1) (fun _ h => (hq _ h).2.2) ha he.symm hx hy.symm ha' hxy
  exact hu.move hst (hp _ _ s fun r => hw (ht r).1)
    (hp _ _ t fun r => (ht r).2.symm ▸ hfw (ht r).1)

theorem IntertwinesOn.twist_on [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (F : IntertwinesOn ρ p D f u) (hr : RigidCentralizer ρ) (hb : CompactTwists ρ) (hc : Continuous ρ)
    (ho : IsOpen D) (hd : Convex ℝ D) (hn : D.Nonempty)
    (hw : D ⊆ W) (hfw : MapsTo f D W) (hp : CoherentOn p W) :
    ∃ B : baseAut b → G, Tendsto B (fixing b) (𝓝 u) ∧
      ∀ᶠ σ in fixing b, IntertwinesOn (twist ρ σ) p D f (B σ) := by
  obtain ⟨q, hq, hs, hm⟩ := F.exists_eqn
  obtain ⟨x, y, hx, hy, hxy, hl⟩ := dominant_in ho hn hq hs
  obtain ⟨B, hB, he⟩ := (hm x y hx hy hxy).exists_tendsto hb hc hr hl
  exact ⟨B, hB, he.mono fun σ hu => of_mark ho hd F.analytic hw hfw hp hq hs hx hy hxy hu⟩

end
end ZilberPink.RiemannCover.LocalAction
