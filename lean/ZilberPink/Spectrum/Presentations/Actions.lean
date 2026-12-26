import ZilberPink.Spectrum.Presentations.Coordinates
import ZilberPink.Spectrum.Presentations.Metric
import ZilberPink.Spectrum.Presentations.Segments

/-!
# Transporting the metric under a change of output coordinates

Equality of the shifted gains preserves the relative laws of all
points with integrable tails. The induced isometry extends to the
completion and takes each true midpoint to the true midpoint.
See §§B2–B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter UniformSpace
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α}

namespace Shifted
variable {X Y : Type*} [Lattice X] [Lattice Y] (T : Shifted L X) (S : Shifted L Y)

theorem point_bounded (O : X) (x : T.Bounded O) :
    (T.tails_bounded O x).point = T.includePoint O x := by
  refine tendsto_nhds_unique (T.tails_bounded O x).limit (tendsto_const_nhds.congr' ?_)
  obtain ⟨a,b,ha,hb⟩ := x.property
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (-a) b))] with n hn
  have h₁ := (T.order O (neg_le.mp ((le_max_left (-a) b).trans hn))).trans ha
  have h₂ := hb.trans (T.order O ((le_max_right (-a) b).trans hn))
  apply congrArg (T.includePoint O)
  exact Subtype.ext (by simp [clip,inf_of_le_left h₂,sup_of_le_left h₁])

structure CallMap where
  map : X → Y
  call : ∀ x y a, S.call (map x) (map y) a = T.call x y a

namespace CallMap
variable {T S} (F : T.CallMap S) {O x y : X} (H : T.Tails O x) (K : T.Tails O y)

def tails : S.Tails (F.map O) (F.map x) :=
  ⟨H.f,H.integrable,H.vanishes,fun t ht => (F.call O x t).trans_le (H.forward t ht),
    fun t ht => (F.call x O t).trans_le (H.reverse t ht)⟩

theorem law : (S.laws (F.map O)).law (F.tails H).point (F.tails K).point =
    (T.laws O).law H.point K.point := by
  apply Transport.Law.ext_test
  intro t
  apply Asymptotic.const_injective (L : Filter α)
  rw [← Tails.call_eq,← Tails.call_eq,F.call]

theorem dist_point : dist (F.tails H).point (F.tails K).point = dist H.point K.point := by
  have he := congrArg Transport.Law.second (F.law H K)
  rw [Transport.RelativeLaws.second,Transport.RelativeLaws.second] at he
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

variable (O)

private def bounded (x : T.Bounded O) := (F.tails (T.tails_bounded O x)).point

private theorem bounded_isometry :
    letI := (T.volume O).metric
    Isometry (F.bounded O) := by
  letI := (T.volume O).metric
  apply Isometry.of_dist_eq
  intro u v
  rw [bounded,bounded,dist_point,point_bounded,point_bounded]
  exact Completion.dist_eq u v

def complete : T.Complete O → S.Complete (F.map O) :=
  letI := (T.volume O).metric
  Completion.extension (F.bounded O)

theorem isometry : Isometry (F.complete O) := by
  letI := (T.volume O).metric
  exact (F.bounded_isometry O).completion_extension

theorem complete_point : F.complete O H.point = (F.tails H).point := by
  letI := (T.volume O).metric
  refine tendsto_nhds_unique ((F.isometry O).continuous.continuousAt.tendsto.comp H.limit) ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp H.limit).congr' (Eventually.of_forall fun n => ?_)
  have he : F.complete O (T.clips O x n) = F.bounded O (T.clip O x n) :=
    Completion.extension_coe (F.bounded_isometry O).uniformContinuous (T.clip O x n)
  change _ = dist (F.complete O (T.clips O x n)) (F.tails H).point
  rw [he,bounded,dist_point,point_bounded]
  rfl

theorem law_complete (u v : T.Complete O) :
    (S.laws (F.map O)).law (F.complete O u) (F.complete O v) = (T.laws O).law u v := by
  letI := (T.volume O).metric
  have hd : DenseRange (T.includePoint O) := Completion.denseRange_coe
  have hc := (F.isometry O).continuous
  apply Transport.Law.ext_test
  intro t
  refine hd.induction_on₂ (p:=fun a b =>
    ((S.laws (F.map O)).law (F.complete O a) (F.complete O b)).test false t =
      ((T.laws O).law a b).test false t) ?_ (fun x y => ?_) u v
  · exact isClosed_eq (((S.laws (F.map O)).continuous_test t).comp (hc.prodMap hc))
      ((T.laws O).continuous_test t)
  dsimp only
  rw [← point_bounded,← point_bounded,complete_point,complete_point,law]

theorem complete_half (u v : T.Complete O) :
    (S.midpoints (F.map O)).half (F.complete O u) (F.complete O v) =
      F.complete O ((T.midpoints O).half u v) := by
  have he := (S.midpoints (F.map O)).mid (F.complete O u) (F.complete O v)
    (F.complete O ((T.midpoints O).half u v))
  have hh := (T.midpoints O).half_dists u v
  simp only [(F.isometry O).dist_eq] at he
  apply dist_eq_zero.mp
  apply (sq_eq_sq₀ dist_nonneg le_rfl).mp
  nlinarith only [he,congrArg (· ^ 2) hh.1,congrArg (· ^ 2) hh.2]

variable {O}

def ends (A : T.Ends O) : S.Ends (F.map O) := ⟨_,_,F.tails A.left,F.tails A.right⟩

theorem center (A : T.Ends O) : (F.ends A).center = F.complete O A.center := by
  unfold Ends.center
  rw [← complete_half,complete_point,complete_point]
  rfl

theorem dist_center (A B : T.Ends O) :
    dist (F.ends A).center (F.ends B).center = dist A.center B.center := by
  rw [center,center,(F.isometry O).dist_eq]

theorem law_center (A B : T.Ends O) :
    ((F.ends A).segments (F.ends B)).midpoints = (A.segments B).midpoints := by
  change (S.laws (F.map O)).law (F.ends A).center (F.ends B).center = _
  rw [center,center,law_complete]
  rfl

end CallMap
end Shifted

namespace Scales
variable (P : Scales (L : Filter α)) (V Z : α → Type)
    [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)]
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, P.s i = Fintype.card (V i) * R)
local notation "T" => P.shifted V hR hs
local notation "C" => P.calculus V

theorem call_point (A B : Family P V) (a : ℝ) :
    (T).call ((C).point A) ((C).point B) a = (C).gap B (A.shift (R*a)) := by
  unfold Shifted.call Shifted.gain
  rw [sup_comm]
  rfl

def changeOutputs [∀ i, DecidableEq (V i)] (g : ∀ i, Matrix (V i) (V i) ℂ)
    (hg : ∀ i, (g i).det ≠ 0) : (T).CallMap T where
  map := Family.changeMap g hg
  call x y a := by
    obtain ⟨A,rfl⟩ := (C).point_surjective x
    obtain ⟨B,rfl⟩ := (C).point_surjective y
    simp only [Family.changeMap_point,call_point,Family.change_shift,Family.gap_change]

def relabelOutputs (e : ∀ i, Z i ≃ V i) :
    (T).CallMap (P.shifted Z hR (fun i => by rw [Fintype.card_congr (e i),hs])) where
  map := Family.relabelMap e
  call x y a := by
    obtain ⟨A,rfl⟩ := (C).point_surjective x
    obtain ⟨B,rfl⟩ := (C).point_surjective y
    simp only [Family.relabelMap_point,call_point,Family.relabel_shift,Family.gap_relabel]

end Scales
end
end ZilberPink.Spectrum.Presentation
