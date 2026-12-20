import ZilberPink.TubePathForward
import ZilberPink.TubePathAvoid
import ZilberPink.TubePathExtensions

/-!
# Uniform control of the last two paths in a neighboring reading
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
namespace VerticalLift
variable {D} {V : Variation (model (D.X x).P) r}
    {E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)}
    (L : D.VerticalLift x V E)

open Arcs Path.Homotopic.Quotient

variable (R S : Arrival (E := E) y) {z : punctured (D.X y).P}

open Equations.Filtered
variable (m : Persistent (E := E)) (g : L.H) (θ : Path (D.X y).w z) {K : Set (D.Loop y)}

include m in
theorem Arrival.near_endpoint (hs : K.Finite) (hg : Generates K) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set B} (hu : U ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 (R.endpoint L g θ), ∃ (t : B) (S : Arrival (E := E) t)
      (f : D.Loop y → D.Loop t) (c w : punctured (D.X t).P) (δ : Path (D.X t).w c) (η : Path c w),
      t ∈ U ∧ Transported R.W (D.X y).w K S.W (D.X t).w f ∧
      (∀ i, (δ i).val = (θ i).val) ∧ (∀ i, (η i).val ∈ Metric.closedBall z.val ρ) ∧
      S.endpoint L g (δ.trans η) = p := by
  obtain ⟨W,hW,hf⟩ := R.forward m hs hg
  obtain ⟨O,hO,ho⟩ := D.near_rectangle θ (inter_mem hW hu) hρ
  filter_upwards [near_extension (R.endpoint L g θ) hO] with p hp
  obtain ⟨⟨⟨t,a⟩,ha⟩,u⟩ := p
  let w : punctured (D.X t).P := ⟨a,ha⟩
  obtain ⟨β,hβ,he⟩ := hp
  change Path (D.inclusion y z) (D.inclusion t w) at β
  have hb (i) := ho _ (hβ ⟨i,rfl⟩)
  let ν : Path y t := β.map D.projection.continuous
  obtain ⟨S,f,hf,ht⟩ := hf t ν (by rintro _ ⟨i,rfl⟩;exact (hb i).1.1)
  obtain ⟨c,δ,η,hδ,hη,hh⟩ := D.rectangle θ β m.1 (fun i => (hb i).2.2.1)
    (fun i j => (hb i).2.2.2 _ (hβ ⟨j,rfl⟩))
  have ht' : t ∈ U := (ho _ (hβ ⟨1,β.target⟩)).1.2
  refine ⟨t,S,f,c,w,δ,η,ht',ht,hδ,fun i => (hη i).symm ▸ (hb i).2.1,?_⟩
  refine Eq.trans ?_ he
  apply congrArg (PathCover.Total.mk (D.inclusion t w))
  change g.val.toPath.trans (S.arc.trans (.mk ((δ.trans η).map (D.inclusion t).continuous))) =
    (g.val.toPath.trans (R.arc.trans (.mk (θ.map (D.inclusion y).continuous)))).trans (.mk β)
  rw [hf,trans_assoc,trans_assoc,trans_assoc]
  exact congrArg (fun h => g.val.toPath.trans (R.arc.trans h)) hh.symm

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
