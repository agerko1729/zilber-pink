import ZilberPink.ZLComponent
import ZilberPink.ZLBridge
import ZilberPink.ZLProject
import ZilberPink.ZLFrame

/-!
# Mapping the lifted affine germ into the same arithmetic component

Projection to the normalized projective coordinates is an
injection on the index sets. Recovery is required only
on coordinates that already represent points of the base.
-/

namespace ZilberPink.Coordinates

open Filter Set MvPolynomial Precision Separation
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r m : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z : ℕ → Subvariety X} {x y : ℕ → X} {z : ℕ → Vec m}

namespace ProjectiveModel

theorem BaseLocus.transfer (B : BaseLocus (M := M) L u j Z x) (h : M.BaseSamples L u g j Z x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (x a) i))
    (hy : ∀ᶠ a in (L : Filter ℕ), M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible L u g (fun a => M.chart j (x a) i - M.chart j (y a) i)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (M.chart j (y a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → w ∈ M.affinePiece j (B.Y a) := by
  filter_upwards [h.mem,B.contains,hy,B.component_germ h hu.2 hM,
    B.N.transfer hu hm h.gap (y := M.chart j ∘ y) he] with a hx hle hy hc ht
  let I := M.chartIdeal j (B.Y a : Set X)
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian I
  have hz (p) (hp : p ∈ E) : ∀ᶠ w in 𝓝 (M.chart j (y a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w p = 0 :=
    ht p (hc p (show p ∈ I from hE ▸ Submodule.subset_span hp))
  filter_upwards [M.eventually_affinePiece j (B.Y a) ⟨x a,hle hx.1,hx.2⟩ hy,
    (eventually_all_finset E).mpr hz] with w hw hh hv
  apply hw
  have hf : I ≤ RingHom.ker (eval w) := by
    rw [← hE,Submodule.span_le]
    exact fun p hp => hh p hp hv
  exact hf

end ProjectiveModel

namespace Variation.FrameChart

variable {V : Variation M r} (i : Fin n ↪ Fin m)

def RecoversBase {w : Vec m} (F : V.FrameChart w) (j : Fin n) : Prop :=
  M.rep (F.base 0) j ≠ 0 ∧ M.chart j (F.base 0) = w ∘ i ∧
    ∀ᶠ v in 𝓝 w, ∀ y, M.rep y j ≠ 0 → M.chart j y = v ∘ i → F.base (F.π v) = y

theorem eventually_recovers (B : ProjectiveModel.BaseLocus (M := M) L u j Z x)
    (h : M.BaseSamples L u g j Z x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hM : M.StableOverAlgebraics) (hm : ∀ k, Moderate L u g (fun a => M.chart j (x a) k))
    (hg : Gap L u g z) (hc : ∀ k, Negligible L u g (fun a => M.chart j (x a) k - z a (i k)))
    (N : Locus.MaximalSystem L u z) (F : ∀ a, V.FrameChart (z a))
    (hF : ∀ᶠ a in (L : Filter ℕ), (F a).RecoversBase i j) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
      Locus.values (N.p a) w - Locus.values (N.p a) (z a) ∈ Locus.free N.s →
        (F a).base ((F a).π w) ∈ (B.Y a : Set X) ∧ M.chart j ((F a).base ((F a).π w)) = w ∘ i := by
  let y := fun a => (F a).base 0
  have he (k) : Negligible L u g (fun a => M.chart j (x a) k - M.chart j (y a) k) := by
    apply (hc k).congr
    filter_upwards [hF] with a ha
    rw [show M.chart j (y a) = z a ∘ i from ha.2.1]
    rfl
  filter_upwards [B.transfer h hu hM hm (hF.mono fun _ h' => h'.1) he,
    B.N.project N i hu hm hg hc,hF] with a ht hp ha
  have hf : Continuous (fun w : Vec m => w ∘ i) := continuous_pi fun k => continuous_apply (i k)
  have hv : Tendsto (fun w : Vec m => w ∘ i) (𝓝 (z a)) (𝓝 (M.chart j (y a))) :=
    ha.2.1.symm ▸ hf.continuousAt.tendsto
  filter_upwards [hv.eventually ht,hp,ha.2.2] with w ht hp hr heq
  obtain ⟨b,hb,hj,he'⟩ := ht (hp heq)
  rw [hr b hj he']
  exact ⟨hb,he'⟩

theorem eventually_landsOn (B : ProjectiveModel.BaseLocus (M := M) L u j Z x)
    (h : M.BaseSamples L u g j Z x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hM : M.StableOverAlgebraics) (hm : ∀ k, Moderate L u g (fun a => M.chart j (x a) k))
    (hg : Gap L u g z) (hc : ∀ k, Negligible L u g (fun a => M.chart j (x a) k - z a (i k)))
    (N : Locus.MaximalSystem L u z) (F : ∀ a, V.FrameChart (z a))
    (hF : ∀ᶠ a in (L : Filter ℕ), (F a).RecoversBase i j) :
    ∀ᶠ a in (L : Filter ℕ), (F a).LandsOn N.s (N.p a) (B.Y a) := by
  exact (eventually_recovers i B h hu hM hm hg hc N F hF).mono fun _ ha =>
    ha.mono fun _ hw he => (hw he).1

end Variation.FrameChart
end ZilberPink.Coordinates
