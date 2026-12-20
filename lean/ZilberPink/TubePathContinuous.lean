import ZilberPink.TubePathNearby
import ZilberPink.TubePathProjectors

/-!
# Continuity of every Hodge projector on the path cover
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

open PuncturedLine
open scoped Matrix.Norms.Elementwise

theorem continuous_frame :
    Continuous (fun p => parts E.moving.variation.label (L.frame m p)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨y,R,g,z,θ,rfl,_⟩ := L.frame_records m u
  obtain ⟨K,hs,hg⟩ := exists_generating_loops (D.X y).P (D.X y).w
  have ht := (D.local_branch y).self_of_nhds.1.tendsto
  rw [D.center] at ht
  have he : Finset.univ.image (D.sites y) = (D.X y).P := by
    apply Finset.coe_injective
    rw [Finset.coe_image,Finset.coe_univ,image_univ,D.cover]
  have hk := near_parts hs hg (D.sites y).injective he θ R.full
  rw [R.repr.2.1] at hk
  let T : (ℤ → Mat E.s) → (ℤ → Mat E.s) := fun P p => L.act g⁻¹ * P p * (L.act g⁻¹)⁻¹
  have hT : Continuous T := continuous_pi fun i => (continuous_const.mul (continuous_apply i)).mul continuous_const
  intro O hO
  change O ∈ 𝓝 (parts _ (L.frame m (R.endpoint L g θ))) at hO
  rw [L.frame_conjugate] at hO
  obtain ⟨ρ,hρ,hk⟩ := hk (T ⁻¹' O) ((hT.tendsto _) hO)
  have hu := (D.local_branch y).and (ht.eventually hk)
  change ∀ᶠ p in 𝓝 (R.endpoint L g θ), parts _ (L.frame m p) ∈ O
  filter_upwards [R.near_endpoint L m g θ hs hg hρ hu] with p hp
  obtain ⟨t,S,f,c,w,δ,η,ht,hf,hδ,hη,rfl⟩ := hp
  have he' : Finset.univ.image (D.branch y t) = (D.X t).P := by
    apply Finset.coe_injective
    rw [Finset.coe_image,Finset.coe_univ,image_univ,ht.1.2]
  rw [L.frame_conjugate]
  exact ht.2 _ he' S.W _ _ f hf δ hδ _ η hη

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
