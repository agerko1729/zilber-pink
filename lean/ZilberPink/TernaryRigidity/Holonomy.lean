import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import ZilberPink.AACDense
import ZilberPink.TernaryRigidity.Branches
import ZilberPink.TernaryRigidity.Deformation
import ZilberPink.TernaryRigidity.Middle

/-!
# Gluing and continuing the projectivity

Appending a loop changes the common chart by the twisted and ordinary
actions. Only a conjugation law on completed loops is needed.
-/

namespace ZilberPink.RiemannCover
open PathCover Path.Homotopic.Quotient
noncomputable section

variable {P : Finset ℂ} {x b : punctured P} {G : Type} [Group G]
    {ρ : Completed b →* G} {p : ∀ x : punctured P, Path x b}
    {D : Set ℂ} {f : ℂ → ℂ} {u : G}

theorem CoherentOn.lastLoop (h : CoherentOn p D) (γ : Path b b) :
    CoherentOn (fun y => (p y).trans γ) D := by
  intro y z s hs
  simp only [mk_trans, h y z s hs, trans_assoc]

end
end ZilberPink.RiemannCover

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine HalfTurns
open scoped Topology
noncomputable section

abbrev basedLoop {P : Finset ℂ} {b : punctured P} (γ : Path b b) : Completed b :=
  Trace.eta _ (.fromPath (.mk γ))

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates Set Filter PathCover RiemannCover AffineLine HalfTurns
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {b : punctured P} {A B D : Charts b}

theorem Congruent.refl (A : Charts b) : Congruent A A :=
  .of_forall fun _ => ⟨1, one_ne_zero, by rw [one_smul]⟩

theorem Congruent.trans (h : Congruent A B) (k : Congruent B D) : Congruent A D := by
  filter_upwards [h, k] with σ h k
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨c, hc, hf⟩ := k
  exact ⟨a*c, mul_ne_zero ha hc, by rw [he, hf, smul_smul]⟩

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Gluing along paths around isolated points

The regular part of the based path cover is path connected. A value
continued from a regular point to the base thus agrees with every
other continuation if it is homotopy invariant and locally constant
under prepending short paths
-/

namespace ZilberPink.PathCover

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

private theorem deleted_disk (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball a r \ {a}) := by
  have he : ball a r \ {a} = (fun z : ℂ => Complex.exp z + a) '' {z | z.re < Real.log r} := by
    ext w
    constructor
    · rintro ⟨hw, hn⟩
      have hn' : w - a ≠ 0 := sub_ne_zero.mpr hn
      refine ⟨Complex.log (w-a), ?_, by simp [Complex.exp_log hn']⟩
      rw [mem_setOf_eq, Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr hn') (by simpa [dist_eq_norm] using hw)
    rintro ⟨z, hz, rfl⟩
    refine ⟨?_, by simp⟩
    simpa [dist_eq_norm, Complex.norm_exp, Real.exp_log hr] using Real.exp_lt_exp.mpr hz
  rw [he]
  exact ((convex_halfSpace_re_lt _).isPathConnected ⟨(Real.log r - 1 : ℝ), by simp⟩).image'
    (Complex.continuous_exp.add continuous_const).continuousOn

variable {P : Finset ℂ} {U : Set (punctured P)}

private theorem regular_neighborhood (hd : ∀ x : punctured P, ∀ᶠ y in 𝓝[≠] x, y ∈ U)
    (x : punctured P) {W : Set (punctured P)} (hW : W ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPathConnected (V ∩ U) := by
  have hh : ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ U := eventually_nhdsWithin_iff.mp (hd x)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_punctured P).isOpenMap_subtype_val.image_mem_nhds (inter_mem hW hh))
  let B := ball x.val r
  let V : Set (punctured P) := Subtype.val ⁻¹' B
  have hb : B ⊆ punctured P := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := h hy
    exact z.property
  have hv (y) (hy : y ∈ V) : y ∈ W ∧ (y ≠ x → y ∈ U) := by
    obtain ⟨z, hz, he⟩ := h hy
    exact Subtype.ext he ▸ hz
  refine ⟨V, continuous_subtype_val.continuousAt (ball_mem_nhds _ hr), fun y hy => (hv y hy).1, ?_⟩
  by_cases hx : x ∈ U
  · have ht : V ⊆ U := fun y hy => (eq_or_ne y x).elim (fun he => he.symm ▸ hx) (hv y hy).2
    rw [inter_eq_left.mpr ht]
    exact (isPathConnected_ball hr).preimage_coe hb
  have he : V ∩ U = Subtype.val ⁻¹' (B \ {x.val}) := by
    ext y
    exact ⟨fun h => ⟨h.1, fun e => hx (Subtype.ext e ▸ h.2)⟩,
      fun h => ⟨h.1, (hv y h.1).2 (fun e => h.2 (congrArg Subtype.val e))⟩⟩
  rw [he]
  exact (deleted_disk _ hr).preimage_coe (fun _ h => hb h.1)

/-- The neighborhood may depend on the path. Only its starting
point has to be regular. -/
theorem regular_path_constant (ho : IsOpen U) (hd : ∀ x : punctured P, ∀ᶠ y in 𝓝[≠] x, y ∈ U)
    {b : punctured P} {D : Type*} (F : ∀ x : U, Path x.val b → D)
    (he : ∀ (x : U) (p q : Path x.val b), mk p = mk q → F x p = F x q)
    (hl : ∀ (x : U) (p : Path x.val b), ∃ V ∈ 𝓝 x.val, ∀ (y : U) (s : Path y.val x.val),
      range s ⊆ V → F y (s.trans p) = F x p)
    (x y : U) (p : Path x.val b) (q : Path y.val b) : F x p = F y q := by
  have hu : Dense U := by
    intro z
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    obtain ⟨_, _, h, ht⟩ := regular_neighborhood hd z hW
    exact ht.nonempty.mono (inter_subset_inter_left _ h)
  have hp : LocalPaths U := by
    intro z W hW
    obtain ⟨V, hv, h, ht⟩ := regular_neighborhood hd z hW
    exact ⟨V, hv, fun t h₁ u h₂ => (ht.joinedIn t h₁ u h₂).mono (inter_subset_inter_left _ h)⟩
  let E : Set (Total b) := Total.proj ⁻¹' U
  have hc := (isCoveringMap (hasBasis_of_isOpen (isOpen_punctured P)) b).isLocalHomeomorph
  let X : Total b := ⟨x.val, mk p.symm⟩
  let Y : Total b := ⟨y.val, mk q.symm⟩
  have hE : IsPathConnected E := ⟨X, x.property, fun _ h => hp.lift hu hc x.property h⟩
  let A (S : Set D) : Set (Total b) := {z | ∃ (h : z.proj ∈ U) (s : Path b z.proj),
    mk s = z.path ∧ F ⟨z.proj, h⟩ s.symm ∈ S}
  have ha (S : Set D) : IsOpen (A S) := by
    rintro z ⟨h, s, hs, hS⟩
    obtain ⟨V, hV, hc⟩ := hl ⟨z.proj, h⟩ s.symm
    obtain ⟨W, hW, hw, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (ho.mem_nhds h))
    refine ⟨W, hw, hz, fun t u hv => ?_⟩
    have ht : t ∈ U := (hW (hv ⟨1, u.target⟩)).2
    refine ⟨ht, s.trans u, ?_, ?_⟩
    · change mk (s.trans u) = z.path.trans (mk u)
      rw [mk_trans, hs]
    change F ⟨t, ht⟩ (s.trans u).symm ∈ S
    rw [Path.trans_symm, hc ⟨t, ht⟩ u.symm (by rw [Path.symm_range]; exact hv.trans (hW.trans inter_subset_left))]
    exact hS
  by_contra h
  let S : Set D := {F x p}
  have hu' : E ⊆ A S ∪ A Sᶜ := by
    intro z hz
    obtain ⟨s, hs⟩ := mk_surjective z.path
    by_cases hS : F ⟨z.proj, hz⟩ s.symm ∈ S
    · exact Or.inl ⟨hz, s, hs, hS⟩
    exact Or.inr ⟨hz, s, hs, hS⟩
  have hx : X ∈ A S := ⟨x.property, p.symm, rfl, by simp [X, S]⟩
  have hy : Y ∈ A Sᶜ := ⟨y.property, q.symm, rfl, by simpa [Y, S] using Ne.symm h⟩
  obtain ⟨z, _,⟨ht, s, hs, h₁⟩, _, t, ht', h₂⟩ := hE.isConnected.isPreconnected _ _ (ha S) (ha Sᶜ) hu'
    ⟨X, x.property, hx⟩ ⟨Y, y.property, hy⟩
  rw [he ⟨z.proj, ht⟩ _ t.symm (by rw [mk_symm, mk_symm, hs, ht'])] at h₁
  exact h₂ h₁

end ZilberPink.PathCover

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}
namespace RayModel
variable {Y : RayModel b}

namespace Disk
variable (W : Disk Y) {x : ℂ} {M : Mat 3}
    (T : RayDisk Y.Q W.v x M W.D)
local notation "q₀" => Y.Q

def area : Area Y where
  W := T.W
  ho := T.W_open
  hc := T.W_convex
  sub := T.outer.trans W.sub
  inside := fun y ht => W.inside y (T.outer ht)
  p := W.p
  coherent := fun x y s h => W.coherent x y s (fun t => T.outer (h t))
  nz := by
    intro y hy
    obtain ⟨c, hc, he⟩ := W.ray_eq (T.outer hy)
    rw [he]
    exact smul_ne_zero hc (T.nonzero hy)
  inj := by
    intro y z hy hz c h
    obtain ⟨u, hu, he⟩ := W.ray_eq (T.outer hy)
    obtain ⟨t, _, hf⟩ := W.ray_eq (T.outer hz)
    rw [he, hf] at h
    apply Subtype.ext
    apply T.injective hy hz
    refine ⟨u⁻¹*(c*t), ?_⟩
    rw [←smul_smul,←smul_smul,←h, inv_smul_smul₀ hu]

theorem reply {u : punctured P} (hu : u.val ∈ T.D) {A : Charts b} {a : V3 ℚ} {N : Set ℂ}
    (h : W.Opens T A a) (hf : T.F (Rturn q₀ a) u.val ∈ N) :
    (W.area T).Reply u A N a := by
  obtain ⟨hn, hl, h⟩ := h
  have hr : RayDisk.Preserves q₀ (Rturn q₀ a) := asChange_isom hn (Y.symm)
  refine ⟨hn, T.D, _, T.D_open, hu, T.inner, T.maps hl,(T.analytic hl _ hu).continuousAt, hf, ?_, h⟩
  intro s t hs ht
  have hh : t.val ∈ T.W := ht.symm ▸ T.maps hl hs
  change ∃ c : ℂ, (Rturn q₀ a).mulVec (Y.carried (W.p s)) = c • Y.carried (W.p t)
  obtain ⟨d, _, he⟩ := W.ray_eq (T.outer (T.inner hs))
  obtain ⟨e, he', hf'⟩ := W.ray_eq (T.outer hh)
  obtain ⟨a', ha⟩ := T.ray hl hr hs
  rw [←ht] at ha
  refine ⟨d*a'*e⁻¹, ?_⟩
  rw [he, hf', mulVec_smul, ha, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ he', mul_one]

theorem tracks_at {y : punctured P} {v : V3 ℝ} {O : Set (V3 ℝ)} {A : Charts b}
    (hy : y.val ∈ T.D) (hA : ∀ᶠ σ in fixing b, (A σ).det ≠ 0)
    (hv : v ≠ 0) (hv' : Middle.cast v ∈ piece W.label (W.H y.val) 0)
    (hn : polar (castQ ℝ q₀) v v ≠ 0) (ho : O ∈ 𝓝 v)
    (hl : midTurn q₀ v ∈ T.L) (he : ∀ a, castV ℝ a ∈ O → W.Opens T A a) :
    Tracks Y (W.p y) A := by
  have hr := W.moving (T.outer (T.inner hy))
  have hh : (midTurn q₀ v).mulVec (W.v y.val) = - W.v y.val :=
    neg_eq_iff_eq_neg.mp (Middle.turn_highest hr.polarized hv' hr.highest)
  have hj := T.fixed hl hy hh
  have hprod : (T.L ×ˢ T.D) ∈ 𝓝 (midTurn q₀ v, y.val) := (T.L_open.prod T.D_open).mem_nhds ⟨hl, hy⟩
  have hk : Tendsto (fun a => T.F (midTurn q₀ a) y.val) (𝓝 v) (𝓝 y.val) := by
    have ht := (T.continuous.continuousAt hprod).tendsto.comp
      ((continuousAt_midTurn hn).tendsto.prodMk_nhds tendsto_const_nhds)
    change Tendsto _ _ (𝓝 (T.F (midTurn q₀ v) y.val)) at ht
    rwa [hj] at ht
  refine ⟨hA, W.area T, v, T.inner hy, rfl, hv, ?_, fun N hN => ?_⟩
  · obtain ⟨t, _, ht⟩ := W.ray_eq (T.outer (T.inner hy))
    rw [ht,←Middle.polar_eq_pairing, map_smul, Middle.orthogonal hr.polarized hv' hr.highest, smul_zero]
  refine ⟨_, inter_mem ho (hk hN), fun a ha => W.reply T hy (he a ha.1) ?_⟩
  rw [←midTurn_rat]
  exact ha.2

theorem local_tracks {t : punctured P} (ht : t.val ∈ W.D) :
    ∃ A : Charts b, ∀ᶠ s in 𝓝 t, s.val ∈ W.D ∧ Tracks Y (W.p s) A := by
  have h := W.moving ht
  obtain ⟨z, hz, hz', hn⟩ := Middle.exists_axis h.polarized h.shape
  have hm : (midTurn q₀ z).mulVec (W.v t.val) = - W.v t.val :=
    neg_eq_iff_eq_neg.mp (Middle.turn_highest h.polarized hz' h.highest)
  obtain ⟨T⟩ := h.exists_rayDisk hm (W.ho.mem_nhds ht)
  have hL := T.L_open.mem_nhds T.matrix
  obtain ⟨U, hU, ha, hb⟩ := common_region hn hL
  obtain ⟨A, hA, O, hO, he⟩ := W.exists_chart T hz hU ha hb
  refine ⟨A, ?_⟩
  obtain ⟨hg, hg'⟩ := Middle.nearby (H := W.H) h hz' hz
  have hc : Tendsto (Subtype.val : punctured P → ℂ) (𝓝 t) (𝓝 t.val) := continuous_subtype_val.tendsto _
  have ho : ∀ᶠ u in 𝓝 z, O ∈ 𝓝 u := eventually_eventually_nhds.mpr hO
  filter_upwards [hc.eventually (T.D_open.eventually_mem T.center), hc.eventually hg',
    hc.eventually (hg.eventually ho), hc.eventually (hg.eventually ((continuousAt_midTurn hn).eventually hL))]
    with s hs hv hu hv'
  have hs' := T.outer (T.inner hs)
  obtain ⟨h₁, h₂, h₃⟩ := hv (W.moving hs')
  exact ⟨hs', W.tracks_at T hs hA h₁ h₂ h₃ hu hv' he⟩

end Disk

theorem Covered.local_tracks (h : Y.Covered)
    (x : punctured P) (hx : x ∈ Y.regular) (p : Path x b) :
    ∃ A : Charts b, Tracks Y p A ∧ ∃ U ∈ 𝓝 x, ∀ (y : punctured P) (γ : Path y x),
      range γ ⊆ U → Tracks Y (γ.trans p) A := by
  obtain ⟨W, hW, he⟩ := h x hx p
  obtain ⟨A, hA⟩ := W.local_tracks hW
  refine ⟨A, hA.self_of_nhds.2.hom he, _, hA, fun y γ hγ => ?_⟩
  have h : Tracks Y (W.p y) A := (hγ ⟨0, γ.source⟩).2
  apply h.hom
  rw [W.coherent _ _ γ (fun t => (hγ (mem_range_self t)).1), Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, he]

end RayModel
end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}
namespace RayModel
local notation "cl" => Path.Homotopic.Quotient.mk
variable {Y : RayModel b}

variable
  {U Z : Area Y} {A B : Charts b}

theorem Area.agree_connectors (hx : x.val ∈ U.W ∩ Z.W) (hp : cl (U.p x) = cl (Z.p x))
    (hy : y.val ∈ U.W ∩ Z.W) : cl (U.p y) = cl (Z.p y) := by
  obtain ⟨s, hs⟩ := inside_path (U.hc.inter Z.hc) (inter_subset_left.trans U.sub) hy hx
  rw [U.coherent y x s (fun t => (hs t).1), Z.coherent y x s (fun t => (hs t).2),
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hp]

set_option maxHeartbeats 800000 in
private theorem reply_agree (hr : LocalAction.RigidCentralizer Y.sys) (hc : Continuous Y.sys)
    (hx : x.val ∈ U.W ∩ Z.W) (hp : cl (U.p x) = cl (Z.p x)) {w : V3 ℚ} {t : ℚ} (ht : t ≠ 0)
    (h : U.Reply x A (U.W ∩ Z.W) w) (h' : Z.Reply x B (U.W ∩ Z.W) (t • w)) :
    ∀ᶠ σ in fixing b, ∃ a : ℚ_[2], a ≠ 0 ∧
      (A σ).mulVec (castVec ℚ_[2] w) = a • (B σ).mulVec (castVec ℚ_[2] w) := by
  obtain ⟨hn, D, f, ho, hd, hs, _, hf, hf', hu, hA⟩ := h
  obtain ⟨_, E, g, ho', hd', hs', _, hg, hg', hv, hB⟩ := h'
  let N := U.W ∩ Z.W
  have hn' : IsOpen N := U.ho.inter Z.ho
  have he : ∀ᶠ r in 𝓝 x.val, r ∈ D ∧ r ∈ E ∧ f r ∈ N ∧ g r ∈ N := by
    filter_upwards [ho.mem_nhds hd, ho'.mem_nhds hd', hf (hn'.mem_nhds hf'), hg (hn'.mem_nhds hg')]
      with r h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  have ha (y : punctured P) (hy : y.val ∈ N) := Area.agree_connectors hx hp hy
  have hfg : f =ᶠ[𝓝 x.val] g := by
    filter_upwards [he] with r h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    let y : punctured P := ⟨r, U.sub (hs h₁)⟩
    let z : punctured P := ⟨f r, U.sub h₃.1⟩
    let z' : punctured P := ⟨g r, U.sub h₄.1⟩
    obtain ⟨c, he⟩ := hu y z h₁ rfl
    obtain ⟨d, he'⟩ := hv y z' h₂ rfl
    rw [turn_parallel _ _ _ ht,←Y.hom (ha y ⟨hs h₁, hs' h₂⟩),←Y.hom (ha z' h₄)] at he'
    have hc' : c ≠ 0 := by
      intro h
      rw [h, zero_smul] at he
      let M := asChange Y.Q w hn
      change M.l.mulVec _ = 0 at he
      have hh := congrArg M.v.mulVec he
      rw [mulVec_mulVec, M.vl, one_mulVec, mulVec_zero] at hh
      exact U.nz y (hs h₁) hh
    have hh : Y.carried (U.p z) = (c⁻¹*d) • Y.carried (U.p z') := by
      rw [←smul_smul,←he', he, inv_smul_smul₀ hc']
    exact congrArg Subtype.val (U.inj z z' h₃.1 h₄.1 _ hh)
  have hh : ∀ᶠ r in 𝓝[≠] x.val, ∀ y z : punctured P, y.val = r → z.val = f r →
      cl (U.p y) = cl (Z.p y) ∧ cl (U.p z) = cl (Z.p z) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with r h y z hy hz
    exact ⟨ha y (hy.symm ▸ show r ∈ N from ⟨hs h.1, hs' h.2.1⟩), ha z (hz.symm ▸ h.2.2.1)⟩
  filter_upwards [hA, hB] with σ h₁ h₂
  obtain ⟨u, hn, hu, hf⟩ := h₁
  obtain ⟨v, _, hv, hg⟩ := h₂
  have ht' : (t : ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr ht
  have he := hf.agree hg (LocalAction.centralizer_twist hr hc σ)
    (hc.comp (continuous_profiniteAction b σ)) ho ho' hd hd' hfg hh
  have hs : castV ℚ_[2] (t • w) = (t : ℚ_[2]) • castV ℚ_[2] w := castVec_smul _ t w
  rw [hs, mulVec_smul, turn_parallel _ _ _ ht',←he, hu] at hv
  exact parallel_of_turn_eq _ _ _ hn hv

theorem Tracks.agree {p : Path x b} (hA : Tracks Y p A) (hB : Tracks Y p B)
    (hx : x ∈ Y.regular) (hY : Y.Covered) :
    Congruent A B := by
  obtain ⟨_, U, u, hU, hp, hu, hu', hA⟩ := hA
  obtain ⟨hb, Z, z, hZ, hq, hz, hz', hB⟩ := hB
  obtain ⟨W, hw, he⟩ := hY x hx p
  obtain ⟨a, ha, heq⟩ := W.ray_eq hw
  rw [←Y.hom he, heq, ←Middle.polar_eq_pairing, map_smul, smul_eq_zero, or_iff_right ha,
    Middle.polar_eq_pairing] at hu' hz'
  obtain ⟨c, hc', he'⟩ := Middle.proportional_of_orthogonal (W.moving hw) hu hz hu' hz'
  let N := U.W ∩ Z.W
  have hn : N ∈ 𝓝 x.val := (U.ho.inter Z.ho).mem_nhds ⟨hU, hZ⟩
  obtain ⟨T, hT, hA⟩ := hA N hn
  obtain ⟨S, hS, hB⟩ := hB N hn
  have hclose : ∀ᶠ t : ℝ in 𝓝 c, t • u ∈ interior S ∧ t ≠ 0 := by
    have h : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    rw [he'] at hS
    exact Filter.Eventually.and (h.continuousAt (interior_mem_nhds.mpr hS)) (eventually_ne_nhds hc')
  obtain ⟨_,⟨hi, ht⟩,⟨t, rfl⟩⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast c) _ hclose
  have ht' : t ≠ 0 := Rat.cast_ne_zero.mp ht
  have hv : ∀ᶠ a in 𝓝 u, a ∈ T ∧ (t : ℝ) • a ∈ S := by
    have h : Continuous (fun w : V3 ℝ => (t : ℝ) • w) := continuous_const.smul continuous_id
    exact (show ∀ᶠ a in 𝓝 u, a ∈ T from hT).and (h.continuousAt (mem_interior_iff_mem_nhds.mp hi))
  apply projective_unique hv hb
  intro a ha
  have hs : castV ℝ (t • a) ∈ S := by
    change castVec ℝ (t • a) ∈ S
    rw [castVec_smul]
    exact ha.2
  exact reply_agree Y.rigid Y.cont ⟨hU, hZ⟩ (hp.trans hq.symm) ht' (hA a ha.1) (hB _ hs)

end RayModel
end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}
namespace RayModel
variable (Y : RayModel b)

/-- A terminal loop, an ordinary rational lift, and their actions
on all twists. The terminal loop can represent a power of `g`. -/
structure Shift (g : Completed b) where
  γ : Path b b
  mat : M3 ℚ
  dyadic : castQ ℚ_[2] mat = (Y.sys g).val.val
  ordinary : ∀ {x : punctured P}, x ∈ Y.regular → ∀ p : Path x b, ∃ c : ℂ, c ≠ 0 ∧
    Y.carried (p.trans γ) = c • (castQ ℂ mat).mulVec (Y.carried p)
  conjugates : ∀ (σ : baseAut b) (a : Completed b), let R := LocalAction.twist Y.sys σ
    R (basedLoop γ * a * (basedLoop γ)⁻¹) = R g * R a * (R g)⁻¹

variable {Y} {g : Completed b} (e : Shift Y g)

namespace Shift

def charts (A : Charts b) : Charts b := fun σ =>
  (Y.sys (profiniteAction b σ g)).val.val * A σ * (Y.sys g)⁻¹.val.val

theorem along (σ : baseAut b) (s : Path x b) (k : Loops x) :
    let R := LocalAction.twist Y.sys σ
    LocalAction.along R (s.trans e.γ) k = R g * LocalAction.along R s k * (R g)⁻¹ := by
  let l : Loops b := .fromPath (.mk e.γ)
  have he (a : Loops b) : changeLoops e.γ a = l * a * l⁻¹ := rfl
  dsimp only
  rw [LocalAction.along_eq, LocalAction.along_eq, changeLoops_path, he, map_mul, map_mul, map_inv]
  exact e.conjugates σ _

theorem intertwines {σ : baseAut b} {u : Y.G} {D : Set ℂ} {f : ℂ → ℂ}
    {p : ∀ y : punctured P, Path y b}
    (h : LocalAction.IntertwinesOn (LocalAction.twist Y.sys σ) p D f u) :
    let R := LocalAction.twist Y.sys σ g
    LocalAction.IntertwinesOn (LocalAction.twist Y.sys σ) (fun y => (p y).trans e.γ) D f (R*u*R⁻¹) := by
  let R := LocalAction.twist Y.sys σ g
  obtain ⟨q, hq, hs, ht⟩ := h.exists_eqn
  refine ⟨h.analytic, q, hq, hs, fun y z hy hz he k w hw => ?_⟩
  rw [e.along, e.along]
  simpa only [mul_assoc, inv_mul_cancel_left] using
    congrArg (fun a => R * a * R⁻¹) (ht y z hy hz he k w hw)

theorem iso :
    (e.mat).transpose * Y.Q * e.mat = Y.Q ∧ (e.mat).det = 1 := by
  let R := e.mat
  let Q := Y.Q
  let f := (algebraMap ℚ ℚ_[2]).mapMatrix (m := Fin 3)
  have h : (f R).transpose * f Q * f R = f Q ∧ (f R).det = 1 := by
    rw [show f R = _ from e.dyadic]
    exact (Y.sys g).property
  constructor
  · apply (show Injective f from Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective)
    rw [map_mul, map_mul]
    exact h.1
  apply (algebraMap ℚ ℚ_[2]).injective
  rw [RingHom.map_det, map_one]
  exact h.2

private theorem cast_mat_vec (K : Type) [Field K] [CharZero K] (R : M3 ℚ) (a : V3 ℚ) :
    castV K (R.mulVec a) = (castQ K R).mulVec (castV K a) :=
  funext fun i => (algebraMap ℚ K).map_mulVec R a i

private def shiftArea (U : Area Y) : Area Y := by
  have hn : (castQ ℂ e.mat).det ≠ 0 := by
    change ((algebraMap ℚ ℂ).mapMatrix e.mat).det ≠ 0
    rw [← RingHom.map_det, e.iso.2, map_one]
    exact one_ne_zero
  have hi := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  refine { U with p := fun y => (U.p y).trans e.γ, coherent := U.coherent.lastLoop e.γ, nz := ?_, inj := ?_ }
  · intro y hy he
    obtain ⟨c, hc, hc'⟩ := e.ordinary (U.inside y hy) (U.p y)
    rw [hc', smul_eq_zero, or_iff_right hc] at he
    exact U.nz y hy (hi (he.trans (mulVec_zero _).symm))
  intro y z hy hz c he
  obtain ⟨a, ha, ha'⟩ := e.ordinary (U.inside y hy) (U.p y)
  obtain ⟨d, _, hd⟩ := e.ordinary (U.inside z hz) (U.p z)
  rw [ha', hd] at he
  apply U.inj _ _ hy hz (a⁻¹*(c*d))
  apply hi
  rw [mulVec_smul,←smul_smul,←smul_smul,←he, inv_smul_smul₀ ha]

private theorem reply_loop {U : Area Y} {A : Charts b} {N : Set ℂ} {a : V3 ℚ}
    (h : U.Reply x A N a) :
    (e.shiftArea U).Reply x (charts (Y := Y) (g := g) A) N ((e.mat).mulVec a) := by
  let R := e.mat
  let Q := Y.Q
  obtain ⟨hn, D, f, ho, hx, hD, hf, hc, ht, hv, hu⟩ := h
  have hi : R.transpose * Q * R = Q := (e.iso).1
  refine ⟨?_, D, f, ho, hx, hD, hf, hc, ht, ?_, ?_⟩
  · rwa [← polar_transport, hi]
  · intro y z hy hz
    obtain ⟨t, h₁⟩ := hv y z hy hz
    have he : castQ ℂ (turn Q (R.mulVec a)) * castQ ℂ R = castQ ℂ R * castQ ℂ (turn Q a) := by
      simp only [castQ, ← Matrix.map_mul, turn_mulVec _ _ R hi]
    have hz' : z.val ∈ U.W := hz.symm ▸ hf hy
    obtain ⟨a', _, hy'⟩ := e.ordinary (U.inside y (hD hy)) (U.p y)
    obtain ⟨c, hc', hzc⟩ := e.ordinary (U.inside z hz') (U.p z)
    refine ⟨a'*t*c⁻¹, ?_⟩
    change (castQ ℂ (turn Q (R.mulVec a))).mulVec (Y.carried ((U.p y).trans e.γ)) =
      (a'*t*c⁻¹) • Y.carried ((U.p z).trans e.γ)
    rw [hy', hzc, mulVec_smul, mulVec_mulVec, he,←mulVec_mulVec, h₁, mulVec_smul,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one]
  filter_upwards [hu] with σ hσ
  obtain ⟨u, hn', he, hu⟩ := hσ
  let M := Y.sys (profiniteAction b σ g)
  let w := (A σ).mulVec (castV ℚ_[2] a)
  have heq : (charts (Y := Y) (g := g) A σ).mulVec (castV ℚ_[2] (R.mulVec a)) = M.val.val.mulVec w := by
    rw [cast_mat_vec, e.dyadic, charts, mulVec_mulVec, mul_assoc]
    rw [show (Y.sys g)⁻¹.val.val * (Y.sys g).val.val = 1 from
      (Y.sys g).val.inv_val, mul_one, ← mulVec_mulVec]
  refine ⟨M * u * M⁻¹, ?_, ?_, e.intertwines hu⟩
  · rwa [heq, ← polar_transport, M.property.1]
  rw [heq]
  change M.val.val * u.val.val * M⁻¹.val.val = _
  rw [he, ← turn_mulVec _ _ _ M.property.1, mul_assoc,
    show M.val.val * M⁻¹.val.val = 1 from M.val.val_inv, mul_one]

theorem tracks {p : Path x b} {A : Charts b} (h : Tracks Y p A) :
    Tracks Y (p.trans e.γ) (charts (Y := Y) (g := g) A) := by
  let R := e.mat
  have hR : IsUnit R.det := by rw [(e.iso).2]; exact isUnit_one
  have hh (K : Type) [Field K] [CharZero K] : castQ K R⁻¹ * castQ K R = 1 := by
    simp only [castQ, ← Matrix.map_mul, nonsing_inv_mul _ hR]
    simp
  obtain ⟨hg, U, v, hx, he, hv, hp, hN⟩ := h
  let v' := (castQ ℝ R).mulVec v
  have h₀ : (castQ ℝ R⁻¹).mulVec v' = v := by rw [show v' = _ from rfl, mulVec_mulVec, hh, one_mulVec]
  refine ⟨?_, e.shiftArea U, v', hx, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hg] with σ hs
    rw [charts, det_mul, det_mul, (Y.sys (profiniteAction b σ g)).property.2,
      (Y.sys g)⁻¹.property.2, one_mul, mul_one]
    exact hs
  · change Path.Homotopic.Quotient.mk ((U.p x).trans e.γ) = _
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, he]
  · intro hz
    exact hv (by rw [← h₀, hz, mulVec_zero])
  · have hC : Middle.cast v' = (castQ ℂ R).mulVec (Middle.cast v) := by
      ext i
      simp [Middle.cast, v', castQ, mulVec, dotProduct]
    have hi : (castQ ℂ R).transpose * castQ ℂ Y.Q * castQ ℂ R = castQ ℂ Y.Q := by
      change castQ ℂ R.transpose * castQ ℂ Y.Q * castQ ℂ R = _
      simp only [castQ, ← Matrix.map_mul]
      exact congrArg (castQ ℂ) (e.iso).1
    obtain ⟨c, _, hc⟩ := e.ordinary (U.inside x hx) p
    rw [hC, hc, ← Middle.polar_eq_pairing, map_smul, ← polar_transport, hi,
      Middle.polar_eq_pairing, hp, smul_zero]
  intro N hn
  obtain ⟨T, hT, ht⟩ := hN N hn
  let F := (castQ ℝ R⁻¹).mulVec
  have hc : Continuous F := continuous_const.matrix_mulVec continuous_id
  refine ⟨F ⁻¹' T, hc.continuousAt (by rwa [show F v' = v from h₀]), fun w hw => ?_⟩
  have hm := ht (R⁻¹.mulVec w) (by rw [cast_mat_vec]; exact hw)
  have he := reply_loop e hm
  rwa [mulVec_mulVec, mul_nonsing_inv R hR, one_mulVec] at he

end Shift
end RayModel
end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}
namespace RayModel
variable {Y : RayModel b}

variable {A B : Charts b}

theorem Covered.congruent (h : Y.Covered) (ho : IsOpen Y.regular)
    (hd : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∈ Y.regular)
    {x y : punctured P} (hx : x ∈ Y.regular) (hy : y ∈ Y.regular)
    {p : Path x b} {q : Path y b} (hA : Tracks Y p A) (hB : Tracks Y q B) :
    Congruent A B := by
  let F (x : Y.regular) (p : Path x.val b) := ∃ A, Tracks Y p A ∧ Congruent A B
  have he (x : Y.regular) (p : Path x.val b) (A : Charts b) (ha : Tracks Y p A) :
      F x p = Congruent A B := by
    apply propext
    refine ⟨fun ⟨D, hD, hb⟩ => ?_, fun hb => ⟨A, ha, hb⟩⟩
    exact (ha.agree hD x.property h).trans hb
  have hm (x : Y.regular) (p q : Path x.val b)
      (hq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) : F x p = F x q := by
    obtain ⟨A, ha, _⟩ := h.local_tracks x.val x.property p
    exact (he x p A ha).trans (he x q A (ha.hom hq)).symm
  have hl (x : Y.regular) (p : Path x.val b) : ∃ U ∈ 𝓝 x.val,
      ∀ (y : Y.regular) (s : Path y.val x.val), range s ⊆ U → F y (s.trans p) = F x p := by
    obtain ⟨A, ha, U, hU, hc⟩ := h.local_tracks x.val x.property p
    exact ⟨U, hU, fun y s hk => (he y _ A (hc _ s hk)).trans (he x p A ha).symm⟩
  have hf := regular_path_constant ho hd
    F hm hl ⟨x, hx⟩ ⟨y, hy⟩ p q
  rw [he ⟨x, hx⟩ p A hA, he ⟨y, hy⟩ q B hB] at hf
  exact hf.mpr (.refl B)

/-- A chart at a regular point gives the same conjugacy for every shift,
with a pointwise eventual conclusion in the coefficient filter. -/
theorem Covered.words (h : Y.Covered) (ho : IsOpen Y.regular)
    (hd : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∈ Y.regular) (hx : x ∈ Y.regular) (p : Path x b) :
    ∃ A : Charts b, (∀ᶠ σ in fixing b, (A σ).det ≠ 0) ∧
      ∀ g : Completed b, Shift Y g → ∀ᶠ σ in fixing b, ∃ c : ℚ_[2],
        (Y.sys (profiniteAction b σ g)).val.val * A σ = c • (A σ * (Y.sys g).val.val) := by
  obtain ⟨A, hA, _⟩ := h.local_tracks x hx p
  refine ⟨A, hA.1, fun g e => ?_⟩
  have hg := h.congruent ho hd hx hx (e.tracks hA) hA
  filter_upwards [hg] with σ he
  obtain ⟨c, _, he⟩ := he
  let U := Y.sys (profiniteAction b σ g)
  let W := Y.sys g
  change U.val.val * A σ * W⁻¹.val.val = c • A σ at he
  refine ⟨c, ?_⟩
  change U.val.val * A σ = c • (A σ * W.val.val)
  rw [←smul_mul_assoc,←he, mul_assoc, show W⁻¹.val.val * W.val.val = 1 from W.val.inv_val, mul_one]

end RayModel
end
end ZilberPink.Fuchsian.SpinSquare
