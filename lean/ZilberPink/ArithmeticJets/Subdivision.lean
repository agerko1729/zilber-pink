import ZilberPink.RiemannArithmeticLoops
import ZilberPink.CharacterOverlap
import ZilberPink.CauchyJetPaths
import ZilberPink.FineGaussian

/-!
# Subdivision of a path class by short paths

The list records intermediate base coordinates in chronological order.
The two endpoints are given by the path class.
-/

namespace ZilberPink.CauchyGate

open PathCover Path.Homotopic.Quotient

inductive Itinerary {P : Finset ℂ} (K : Set ℂ) (δ : ℝ) :
    {z w : punctured P} → List ℂ → Path.Homotopic.Quotient z w → Prop
  | one {z w : punctured P} (γ : Path z w) (hw : w.val ∈ K)
      (hγ : ∀ t, dist (γ t).val w.val ≤ δ) : Itinerary K δ [] (mk γ)
  | cons {z y w : punctured P} {s : List ℂ} {β : Path.Homotopic.Quotient y w}
      (γ : Path z y) (hy : y.val ∈ K) (hγ : ∀ t, dist (γ t).val y.val ≤ δ)
      (hs : Itinerary K δ s β) : Itinerary K δ (y.val :: s) ((mk γ).trans β)

namespace Itinerary
variable {P : Finset ℂ} {K : Set ℂ} {δ ε : ℝ} {z y w : punctured P}
    {s t : List ℂ} {α : Path.Homotopic.Quotient z y} {β : Path.Homotopic.Quotient y w}

theorem mono (hs : Itinerary K δ s α) (he : δ ≤ ε) : Itinerary K ε s α := by
  induction hs with
  | one γ h hγ => exact .one γ h (fun t => (hγ t).trans he)
  | cons γ h hγ _ ih => exact .cons γ h (fun t => (hγ t).trans he) ih

theorem trans (hs : Itinerary K δ s α) (ht : Itinerary K δ t β) :
    Itinerary K δ (s ++ y.val :: t) (α.trans β) := by
  induction hs with
  | one γ h hγ => exact .cons γ h hγ ht
  | cons γ h hγ _ ih =>
    rw [trans_assoc]
    exact .cons γ h hγ (ih ht)

private theorem backward (γ : Path z y) (hz : z.val ∈ K) (hγ : ∀ t, dist (γ t).val y.val ≤ δ / 2) :
    Itinerary K δ [] (mk γ).symm := by
  refine .one γ.symm hz fun t => ?_
  have hh := hγ 0
  rw [γ.source,dist_comm] at hh
  exact (dist_triangle _ y.val _).trans ((add_le_add (hγ _) hh).trans_eq (add_halves δ))

private theorem reverse_trans (γ : Path z y) (β : Path.Homotopic.Quotient y w) :
    ((mk γ).trans β).symm = β.symm.trans (mk γ).symm := by
  obtain ⟨η,rfl⟩ := mk_surjective β
  exact congrArg mk (Path.trans_symm γ η)

theorem symm (hs : Itinerary K (δ / 2) s α) (hz : z.val ∈ K) :
    Itinerary K δ s.reverse α.symm := by
  induction hs with
  | one γ _ hγ => exact backward γ hz hγ
  | cons γ h hγ _ ih =>
    rw [List.reverse_cons,reverse_trans]
    exact (ih h).trans (backward γ hz hγ)

end Itinerary
end ZilberPink.CauchyGate

namespace ZilberPink.Energy.Characters
open Function Set Filter PathCover Cut Hermitian
open scoped Topology
noncomputable section
variable {B : Type*} [TopologicalSpace B] {q : ℕ} {D : Family B q} {x : B}

/-- The homeomorphisms chosen by a chart need not vary continuously.
Their based action near the center can be realized with arbitrarily
small uniform displacement. -/
theorem Chart.near_change (C : Chart D x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ h : y ∈ C.patch, ∃ e : Change (D.X x) (D.X y),
      e.loops = (C.e y h).loops ∧ ∀ z : ℂ, dist (e.map z) z < ε := by
  obtain ⟨A⟩ := exists_motionBumps (D.marked_injective x)
  obtain ⟨S,hS,_,hb,_⟩ := uniform_motion_differential A.compact_disks (fun _ _ => A.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => A.outside t hz) A.at_center
  have hd : ∀ᶠ t in 𝓝 (D.marked x x), ∀ z ∈ A.disks, dist (A.motion t z) z < ε := by
    apply A.compact_disks.eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun p : (Option (Fin q) → ℂ) × ℂ => dist (A.motion p.1 p.2) p.2) :=
      A.smooth.continuous.dist continuous_snd
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa [A.at_center] using hε)
  filter_upwards [C.opened.mem_nhds C.mem,(D.continuousAt_marked x).tendsto.eventually hS,
    (D.continuousAt_marked x).tendsto.eventually hd] with y hy ht hd
  obtain ⟨g,hg,_⟩ := exists_diffeomorphism (A.smooth_plane (D.marked x y)) (hb _ ht)
  have hc (i) : g (D.sites x i) = D.branch x y i := by
    have hm := A.moves (D.marked x y) (some i)
    rw [← hg] at hm
    simpa only [Family.marked,D.center] using hm
  let e := Change.mk g (D.maps _ _ _ hc (C.cover y hy))
    (show g (D.X x).w = (D.X y).w.val by rw [hg]; exact A.moves _ none)
  have he : e.Small := by
    change Differentiable ℝ (g : ℂ → ℂ) ∧ _
    refine ⟨?_,?_⟩
    · rw [hg]
      exact (A.smooth_plane _).differentiable (by norm_num)
    change ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
    rw [hg]
    exact hb _ ht
  refine ⟨hy,e,Change.loops_eq_of_small he (C.isSmall _ _) ?_,fun z => ?_⟩
  · rw [← D.cover]
    rintro _ ⟨i,rfl⟩
    exact (hc i).trans (C.values y hy i).symm
  change dist (g z) z < ε
  rw [hg]
  by_cases hz : z ∈ A.disks
  · exact hd z hz
  rwa [A.outside _ hz,dist_self]

end
end ZilberPink.Energy.Characters

namespace ZilberPink.ArithmeticFrame
open Set Metric
variable {P : Finset ℂ} {K : Set ℂ}

/-- A whole neighborhood of a puncture-free configuration uses
one truncation ratio and path radius. No labeling of the perturbed
punctures is required. -/
theorem nearby_shortTransport (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (ε δ : ℝ) (m : ℕ), 0 < ε ∧ 0 < δ ∧ 0 < m ∧
      ∀ (Q : Finset ℂ), (Q : Set ℂ) ⊆ cthickening ε (P : Set ℂ) →
        cthickening ε K ⊆ PathCover.punctured Q ∧ ShortTransport Q (cthickening ε K) δ m := by
  obtain ⟨s,hs,hu⟩ := hK.exists_cthickening_subset_open (PathCover.isOpen_punctured P) hP
  obtain ⟨δ,m,hδ,hm,H⟩ := exists_shortTransport (half_pos hs)
  refine ⟨s/8,δ,m,by positivity,hδ,hm,fun Q hQ => ?_⟩
  have hsep : ∀ y ∈ Q, ∀ x ∈ cthickening (s/8) K, s/2 ≤ dist y x := by
    have near (S : Set ℂ) : cthickening (s/8) S ⊆ thickening (s/4) S :=
      cthickening_subset_thickening' (by positivity) (by linarith) S
    intro y hy x hx
    obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.mp (near _ (hQ hy))
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp (near _ hx)
    by_contra! hd
    have hwz : dist w z ≤ s := by
      rw [dist_comm y w] at hyw
      linarith [dist_triangle w y z,dist_triangle y x z]
    exact hu (mem_cthickening_of_dist_le _ _ _ _ hz hwz) hw
  refine ⟨fun x hx hx' => ?_,H Q _ hK.cthickening hsep⟩
  have hb := hsep x hx' x hx
  rw [dist_self] at hb
  linarith

end ZilberPink.ArithmeticFrame

namespace ZilberPink.CauchyGate.Itinerary
open PathCover Metric Set Function Path.Homotopic.Quotient Precision
open scoped unitInterval
noncomputable section

private theorem gaussian (x : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ Gaussian.field, dist q x < η := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (‖x‖+1) (2/η)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨y,hy,_,_⟩ := Gaussian.approx_clear m x ((le_max_left ..).trans hm.le)
  have hu := (div_lt_iff₀ hη).mp ((le_max_right ..).trans_lt hm)
  refine ⟨Gaussian.approx m x,hy ▸ y.property,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (Gaussian.approx_error m x).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))

private theorem gaussian_avoiding (x : ℂ) {η : ℝ} (hη : 0 < η) (S : Finset ℂ) :
    ∃ q ∈ Gaussian.field, q ∉ S ∧ dist q x < η := by
  have hd : Dense (Gaussian.field : Set ℂ) := by
    refine Metric.dense_iff.mpr fun z r hr => ?_
    obtain ⟨q,hq,hz⟩ := gaussian z hr
    exact ⟨q,hz,hq⟩
  obtain ⟨q,hq,hg,hs⟩ := Metric.dense_iff.mp (hd.diff_finset S) x η hη
  exact ⟨q,hg,hs,hq⟩

variable {P : Finset ℂ} {x y u w : punctured P} {η : ℝ} {K : Set ℂ} {γ : I → ℂ}

private theorem connector {c : ℂ} (hU : ball c η ⊆ punctured P)
    (hx : x.val ∈ ball c η) (hy : y.val ∈ ball c η) :
    ∃ α : Path x y, ∀ i, (α i).val ∈ ball c η := by
  have h := (isPathConnected_ball (dist_nonneg.trans_lt (mem_ball.mp hx))).joinedIn _ hx _ hy
  let p : Path x y :=
    { toFun := fun i => ⟨h.somePath i,hU (h.somePath_mem i)⟩
      continuous_toFun := h.somePath.continuous.subtype_mk _
      source' := Subtype.ext h.somePath.source
      target' := Subtype.ext h.somePath.target }
  exact ⟨p,h.somePath_mem⟩

/-- Connect the ends of a subpath to nearby prescribed vertices. -/
def detour (p : Path x y) {a b : I} (α : Path u (p a)) (β : Path (p b) w) : Path u w :=
  α.trans ((p.subpath a b).trans β)

theorem detour_trans {v : punctured P} (p : Path x y) {a b c : I}
    (α : Path u (p a)) (β : Path (p b) w) (ρ : Path (p c) v) :
    (mk (detour p α ρ)).trans (mk (detour p ρ.symm β)) = mk (detour p α β) := by
  have h := Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p a c b⟩
  rw [mk_trans] at h
  simp only [detour,mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk ρ),trans_symm,refl_trans,← trans_assoc (mk (p.subpath a c)),h]

/-- The bound holds for every projected path close to the reference
function, with arbitrary short detours at both subdivision times. -/
def Works (γ : I → ℂ) (K : Set ℂ) (η : ℝ) (a b : I) (s : List ℂ) : Prop :=
  ∀ (P : Finset ℂ), K ⊆ punctured P → ∀ {x y u w : punctured P}
    (p : Path x y), (∀ i, dist (p i).val (γ i) < η) →
    ∀ (α : Path u (p a)) (β : Path (p b) w),
      (∀ i, dist (α i).val (γ a) < η) → (∀ i, dist (β i).val (γ b) < η) →
      Itinerary K (3*η) s (mk (detour p α β))

theorem one_step {a b : I} (hab : a ≤ b) (hK : ball (γ b) η ⊆ K)
    (hd : ∀ t ∈ Icc a b, dist (γ t) (γ b) < η) : Works γ K η a b [] := by
  intro P _ x y u w p hp α β hα hβ
  have hw : dist w.val (γ b) < η := by simpa using hβ 1
  refine .one _ (hK hw) fun i => ?_
  have he : ∃ t ∈ Icc a b, dist ((detour p α β) i).val (γ t) < η := by
    have hr := mem_range_self (f := detour p α β) i
    rw [show range (detour p α β) = _ from Path.trans_range ..,
      Path.trans_range,p.range_subpath_of_le a b hab] at hr
    rcases hr with ⟨j,hj⟩ | ⟨j,h',hj⟩ | ⟨j,hj⟩
    · exact ⟨a,left_mem_Icc.mpr hab,hj ▸ hα j⟩
    · exact ⟨j,h',hj ▸ hp j⟩
    · exact ⟨b,right_mem_Icc.mpr hab,hj ▸ hβ j⟩
  obtain ⟨t,ht,he⟩ := he
  rw [dist_comm] at hw
  linarith only [he,hd t ht,hw,dist_triangle ((detour p α β) i).val (γ t) w.val,
    dist_triangle (γ t) (γ b) w.val]

theorem Works.trans {a b c : I} {s t : List ℂ} (hs : Works γ K η a c s)
    (ht : Works γ K η c b t) (hK : ball (γ c) η ⊆ K) {v : ℂ}
    (hv : dist v (γ c) < η) : Works γ K η a b (s ++ v :: t) := by
  intro P hu x y u w p hp α β hα hβ
  let z : punctured P := ⟨v,hu (hK hv)⟩
  obtain ⟨ρ,hρ⟩ := connector (x:=p c) (y:=z) (hK.trans hu) (hp c) hv
  have hl := hs P hu p hp α ρ hα hρ
  have hr := ht P hu p hp ρ.symm β (fun i => hρ _) hβ
  rw [← detour_trans p α β ρ]
  exact hl.trans hr

private theorem subdivision (S : Finset ℂ) (hg : Continuous γ) (hη : 0 < η) (hK : ∀ i, ball (γ i) η ⊆ K) :
    ∃ s : List ℂ, s ≠ [] ∧ s.Nodup ∧ (∀ q ∈ s, q ∈ Gaussian.field ∧ q ∈ K ∧ q ∉ S) ∧
      Works γ K η 0 1 s := by
  classical
  obtain ⟨r,hr,h⟩ := uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) η hη
  let d := min (r/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hr) (by norm_num)
  have ha (a b : I) (hab : a ≤ b) (hle : b.val-a.val ≤ d) : Works γ K η a b [] := by
    refine one_step hab (hK b) fun t ht => h ?_
    change dist t.val b.val < r
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show t.val ≤ b.val from ht.2))]
    have h' : b.val-a.val ≤ r/2 := hle.trans (min_le_left ..)
    exact lt_of_le_of_lt (by linarith only [h',show a.val ≤ t.val from ht.1]) (half_lt_self hr)
  have step (n : ℕ) (a b : I) (hab : a ≤ b) (hle : b.val-a.val ≤ (n:ℝ)*d) :
      ∃ s : List ℂ, (s = [] → b.val-a.val ≤ d) ∧ s.Nodup ∧
        (∀ q ∈ s, q ∈ Gaussian.field ∧ q ∈ K ∧ q ∉ S) ∧ Works γ K η a b s := by
    induction n generalizing a with
    | zero =>
      have h' : b.val-a.val ≤ d := hle.trans (by simp [hd.le])
      exact ⟨[],fun _ => h',by simp,by simp,ha a b hab h'⟩
    | succ n ih =>
      by_cases he : b.val-a.val ≤ d
      · exact ⟨[],fun _ => he,by simp,by simp,ha a b hab he⟩
      let c : I := ⟨a.val+d,add_nonneg a.property.1 hd.le, by linarith only [he,b.property.2]⟩
      have hac : a ≤ c := le_add_of_nonneg_right hd.le
      have hcb : c ≤ b := by change a.val+d ≤ b.val; linarith only [he]
      have hi : b.val-c.val ≤ (n:ℝ)*d := by
        rw [Nat.cast_succ,add_mul,one_mul] at hle
        change b.val-(a.val+d) ≤ _
        linarith only [hle]
      obtain ⟨s,_,hn,hs,hu⟩ := ih c hcb hi
      obtain ⟨q,hq,hv,hc⟩ := gaussian_avoiding (γ c) hη (S ∪ s.toFinset)
      simp only [Finset.mem_union,List.mem_toFinset,not_or] at hv
      have h' : Works γ K η a c [] := ha a c hac (le_of_eq (add_sub_cancel_left _ _))
      exact ⟨q::s,by simp,List.nodup_cons.mpr ⟨hv.2,hn⟩,
        List.forall_mem_cons.mpr ⟨⟨hq,hK c hc,hv.1⟩,hs⟩,h'.trans hu (hK c) hc⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  obtain ⟨s,he,hn',hs,hu⟩ := step n 0 1 zero_le_one
    (by change 1-0 ≤ _; rw [sub_zero]; exact ((div_lt_iff₀ hd).mp hn).le)
  refine ⟨s,fun h0 => ?_,hn',hs,hu⟩
  have hh : 1-0 ≤ d := he h0
  linarith only [hh,show d ≤ 1/2 from min_le_right ..]

private theorem detour_full {x' y' : punctured P}
    (p : Path x y) (hx : x' = x) (hy : y' = y) :
    mk (((Path.refl x).cast rfl hx).trans ((p.cast hx hy).trans ((Path.refl y).cast hy rfl))) =
      mk p := by
  subst x'
  subst y'
  simp

/-- One list of Gaussian-rational intermediate vertices works
for all sufficiently close projected paths. The puncture set may
vary as long as it misses K. The paths keep their exact classes. -/
theorem distinct_vertices (S : Finset ℂ) (hg : Continuous γ) (hη : 0 < η) (hK : ∀ i, ball (γ i) η ⊆ K) :
    ∃ s : List ℂ, s ≠ [] ∧ s.Nodup ∧ (∀ q ∈ s, q ∈ Gaussian.field ∧ q ∈ K ∧ q ∉ S) ∧
      ∀ {P : Finset ℂ}, K ⊆ punctured P → ∀ {x y : punctured P} (p : Path x y),
        (∀ i, dist (p i).val (γ i) < η) → Itinerary K (3*η) s (mk p) := by
  obtain ⟨s,hne,hn,hs,h⟩ := subdivision S hg hη hK
  refine ⟨s,hne,hn,hs,?_⟩
  intro P hP x y p hp
  have hx := hp 0
  have hy := hp 1
  rw [p.source] at hx
  rw [p.target] at hy
  have hr := h P hP p hp ((Path.refl x).cast rfl p.source) ((Path.refl y).cast p.target rfl)
    (fun _ => hx) (fun _ => hy)
  rwa [detour,p.subpath_zero_one,detour_full] at hr

theorem gaussian_vertices (hg : Continuous γ) (hη : 0 < η) (hK : ∀ i, ball (γ i) η ⊆ K) :
    ∃ s, (∀ q ∈ s, q ∈ Gaussian.field ∧ q ∈ K) ∧
      ∀ {P : Finset ℂ}, K ⊆ punctured P → ∀ {x y : punctured P} (p : Path x y),
        (∀ i, dist (p i).val (γ i) < η) → Itinerary K (3*η) s (mk p) := by
  obtain ⟨s,_,_,hs,h⟩ := distinct_vertices ∅ hg hη hK
  exact ⟨s,fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩,h⟩

end
end ZilberPink.CauchyGate.Itinerary

namespace ZilberPink.CauchyGate
open Metric Set Function PathCover Energy.Characters ArithmeticFrame Precision
open scoped unitInterval Topology
noncomputable section
variable {J : Type} [Finite J]

/-- All intermediate vertices are distinct, and each lies at least
the given distance from the base and the other vertices. -/
structure VertexGaps (κ : ℝ) (z : ℂ) (s : List ℂ) : Prop where
  nonempty : s ≠ []
  nodup : s.Nodup
  base : ∀ x ∈ s, κ ≤ dist x z
  between : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → κ ≤ dist x y

theorem VertexGaps.reverse {κ : ℝ} {z : ℂ} {s : List ℂ} (h : VertexGaps κ z s) :
    VertexGaps κ z s.reverse := by
  refine ⟨by simpa using h.nonempty,by simpa using h.nodup,?_,?_⟩
  · simpa only [List.mem_reverse] using h.base
  · simpa only [List.mem_reverse] using h.between

/-- Includes the initial edge and the edge returning to the base. -/
theorem VertexGaps.chain {κ : ℝ} {z : ℂ} {s : List ℂ} (h : VertexGaps κ z s) :
    List.IsChain (fun x y => κ ≤ dist x y) (z :: (s ++ [z])) := by
  have hp : List.Pairwise (fun x y => κ ≤ dist x y) s :=
    List.Pairwise.imp_of_mem (fun hx hy hn => h.between _ hx _ hy hn) h.nodup
  have ht : List.Pairwise (fun x y => κ ≤ dist x y) (s ++ [z]) := by
    rw [List.pairwise_append]
    exact ⟨hp,by simp,by simpa using h.base⟩
  cases s with
  | nil => exact (h.nonempty rfl).elim
  | cons x s =>
    rw [List.cons_append,List.isChain_cons_cons,dist_comm]
    exact ⟨h.base _ (List.mem_cons_self ..),ht.isChain⟩

private theorem uniform_gap (z : ℂ) (s : J → List ℂ) (hne : ∀ j, s j ≠ [])
    (hn : ∀ j, (s j).Nodup) (hz : ∀ j, z ∉ s j) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ η ∧ ∀ y, dist y z < κ → ∀ j, VertexGaps κ y (s j) := by
  classical
  letI := Fintype.ofFinite J
  let S := insert z (Finset.univ.biUnion fun j => (s j).toFinset)
  have hs (j) (x) (hx : x ∈ s j) : x ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hx⟩)
  have hz' : z ∈ S := Finset.mem_insert_self ..
  let d := fun p : ℂ × ℂ => if p.1 = p.2 then 1 else dist p.1 p.2
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (S ×ˢ S) d ⟨(z,z),Finset.mem_product.mpr ⟨hz',hz'⟩⟩
  have hd : 0 < d p := by
    dsimp [d]
    split
    · exact zero_lt_one
    · exact dist_pos.mpr (by assumption)
  have hl (x) (hx : x ∈ S) (u) (hu : u ∈ S) (h : x ≠ u) : d p ≤ dist x u := by
    simpa only [d,if_neg h] using hp (x,u) (Finset.mem_product.mpr ⟨hx,hu⟩)
  let κ := min η (d p/2)
  have hκ : κ ≤ d p/2 := min_le_right ..
  refine ⟨κ,lt_min hη (half_pos hd),min_le_left ..,fun y hy j => ⟨hne j,hn j,?_,?_⟩⟩
  · intro x hx
    have hh := hl x (hs j x hx) z hz' (fun h => hz j (h ▸ hx))
    linarith only [hh,hκ,hy,dist_triangle x y z]
  · intro x hx u hu he
    exact (hκ.trans (half_le_self hd.le)).trans (hl x (hs j x hx) u (hs j u hu) he)

/-- A single arithmetic subdivision for each word, valid for
both directions throughout a neighborhood of the marked plane. -/
theorem nearby_separated_itineraries (X : Plane) (g : J → X.G) :
    ∃ (K : Set ℂ) (η δ : ℝ) (m : ℕ) (s : J → List ℂ),
      IsCompact K ∧ 0 < η ∧ 0 < δ ∧ 0 < m ∧ (∀ j z, z ∈ s j → z ∈ Gaussian.field ∧ z ∈ K) ∧
      ∀ (Y : Plane) (e : Change X Y), (∀ z, dist (e.map z) z < η) →
        K ⊆ punctured Y.P ∧ Y.w.val ∈ K ∧ ShortTransport Y.P K δ m ∧
          ∀ j, Itinerary K (δ/2) (s j) (e.loops (g j)).toPath ∧ VertexGaps η Y.w.val (s j) := by
  choose p hp using fun j => Path.Homotopic.Quotient.mk_surjective (g j).toPath
  let r (j : J) (i : I) := (p j i).val
  have hc (j) : Continuous (r j) := continuous_subtype_val.comp (p j).continuous
  let U := {X.w.val} ∪ ⋃ j, range (r j)
  have hU : IsCompact U := isCompact_singleton.union (isCompact_iUnion fun j => isCompact_range (hc j))
  have hP : U ⊆ punctured X.P := union_subset (singleton_subset_iff.mpr X.w.property)
    (iUnion_subset fun j => range_subset_iff.mpr fun i => (p j i).property)
  obtain ⟨ε,δ,m,hε,hδ,hm,hQ⟩ := nearby_shortTransport hU hP
  let K := cthickening ε U
  let η := min ε (δ/6)
  have hη : 0 < η := lt_min hε (by positivity)
  have h₁ : η ≤ ε := min_le_left ..
  have h₂ : 3*η ≤ δ/2 := by have h : η ≤ δ/6 := min_le_right ..; linarith
  have hB (x : ℂ) (hx : x ∈ U) : ball x η ⊆ K := fun y hy =>
    mem_cthickening_of_dist_le _ _ _ _ hx ((mem_ball.mp hy).le.trans h₁)
  choose s hne hn hs H using fun j => Itinerary.distinct_vertices {X.w.val} (hc j) hη
    (fun i => hB _ (Or.inr (mem_iUnion_of_mem j (mem_range_self i))))
  have hz (j) : X.w.val ∉ s j := fun h => (hs j _ h).2.2 (Finset.mem_singleton_self _)
  obtain ⟨κ,hκ,hκη,hgaps⟩ := uniform_gap X.w.val s hne hn hz hη
  refine ⟨K,κ,δ,m,s,hU.cthickening,hκ,hδ,hm,fun j z h => ⟨(hs j z h).1,(hs j z h).2.1⟩,
    fun Y e hclose => ?_⟩
  have he (z) := (hclose z).trans_le hκη
  have hY : (Y.P : Set ℂ) ⊆ cthickening ε (X.P : Set ℂ) := by
    intro y hy
    obtain ⟨x,rfl⟩ := e.map.surjective y
    have hx : x ∈ X.P := by
      by_contra! hn
      have hh : e.map x ∈ punctured Y.P := e.image ▸ mem_image_of_mem _ hn
      exact hh hy
    exact mem_cthickening_of_dist_le _ _ _ _ hx ((he x).le.trans h₁)
  obtain ⟨hu,hT⟩ := hQ Y.P hY
  refine ⟨hu,?_,hT,fun j => ?_⟩
  · rw [← e.center]
    exact hB _ (Or.inl rfl) (he _)
  refine ⟨?_,hgaps _ (by rw [← e.center]; exact hclose _) j⟩
  have hg : FundamentalGroup.fromPath (.mk (p j)) = g j := hp j
  rw [← hg,e.loops_apply]
  exact (H j hu (e.onPath (p j)) (fun i => he (r j i))).mono h₂

theorem nearby_itineraries (X : Plane) (g : J → X.G) :
    ∃ (K : Set ℂ) (η δ : ℝ) (m : ℕ) (s : J → List ℂ),
      IsCompact K ∧ 0 < η ∧ 0 < δ ∧ 0 < m ∧ (∀ j z, z ∈ s j → z ∈ Gaussian.field ∧ z ∈ K) ∧
      ∀ (Y : Plane) (e : Change X Y), (∀ z, dist (e.map z) z < η) →
        K ⊆ punctured Y.P ∧ Y.w.val ∈ K ∧ ShortTransport Y.P K δ m ∧
          ∀ j, Itinerary K (δ/2) (s j) (e.loops (g j)).toPath := by
  obtain ⟨K,η,δ,m,s,hK,hη,hδ,hm,hs,H⟩ := nearby_separated_itineraries X g
  refine ⟨K,η,δ,m,s,hK,hη,hδ,hm,hs,fun Y e he => ?_⟩
  obtain ⟨hu,hb,hT,h⟩ := H Y e he
  exact ⟨hu,hb,hT,fun j => (h j).1⟩

/-- The words are transported by the original local marking, even
if the chart's chosen homeomorphisms are not continuous in the base. -/
theorem marked_separated_itineraries {B : Type*} [TopologicalSpace B] {q : ℕ} {D : Family B q} {b : B}
    (Z : Chart D b) (g : J → (D.X b).G) :
    ∃ (K : Set ℂ) (η δ : ℝ) (m : ℕ) (s : J → List ℂ), IsCompact K ∧ 0 < η ∧ 0 < δ ∧ 0 < m ∧
      (∀ j z, z ∈ s j → z ∈ Gaussian.field ∧ z ∈ K) ∧
      ∀ᶠ y in 𝓝 b, ∃ h : y ∈ Z.patch,
        K ⊆ punctured (D.X y).P ∧ (D.X y).w.val ∈ K ∧ ShortTransport (D.X y).P K δ m ∧
          ∀ j, Itinerary K (δ/2) (s j) ((Z.e y h).loops (g j)).toPath ∧ VertexGaps η (D.X y).w.val (s j) := by
  obtain ⟨K,η,δ,m,s,hK,hη,hδ,hm,hs,H⟩ := nearby_separated_itineraries (D.X b) g
  refine ⟨K,η,δ,m,s,hK,hη,hδ,hm,hs,?_⟩
  filter_upwards [Z.near_change hη] with y hy
  obtain ⟨h,e,he,hd⟩ := hy
  refine ⟨h,?_⟩
  rw [← he]
  exact H _ e hd

theorem marked_itineraries {B : Type*} [TopologicalSpace B] {q : ℕ} {D : Family B q} {b : B}
    (Z : Chart D b) (g : J → (D.X b).G) :
    ∃ (K : Set ℂ) (δ : ℝ) (m : ℕ) (s : J → List ℂ), IsCompact K ∧ 0 < δ ∧ 0 < m ∧
      (∀ j z, z ∈ s j → z ∈ Gaussian.field ∧ z ∈ K) ∧
      ∀ᶠ y in 𝓝 b, ∃ h : y ∈ Z.patch,
        K ⊆ punctured (D.X y).P ∧ (D.X y).w.val ∈ K ∧ ShortTransport (D.X y).P K δ m ∧
          ∀ j, Itinerary K (δ/2) (s j) ((Z.e y h).loops (g j)).toPath := by
  obtain ⟨K,_,δ,m,s,hK,_,hδ,hm,hs,H⟩ := marked_separated_itineraries Z g
  refine ⟨K,δ,m,s,hK,hδ,hm,hs,?_⟩
  filter_upwards [H] with y hy
  obtain ⟨h,hu,hb,hT,ha⟩ := hy
  exact ⟨h,hu,hb,hT,fun j => (ha j).1⟩

end
end ZilberPink.CauchyGate
