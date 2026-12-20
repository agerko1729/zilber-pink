import ZilberPink.TubePathContinuous
import ZilberPink.TubeHorizontalPatch
import ZilberPink.TubeHorizontalFrame
import ZilberPink.RemovableFamilyProduct

/-!
# Horizontal periods above the complement of the exceptional set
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

open WeightEstimate Equations.Filtered Equations.Filtered.Exceptional Equations.ProjectionPatches
open scoped Matrix.Norms.Frobenius
variable (m : Persistent (E := E)) {k n l : ℕ}
    (A : ParameterBall k n) {s : Fin l → Fin n} {a : Vec k × ℂ}
    {G : Vec k × ℂ → Cover (D := D) (x := x)}

def Above (s : Fin l → Fin n) (G : Vec k × ℂ → Cover (D := D) (x := x)) (u : Vec k × ℂ) :=
  deleted s (A.g u.1) = (D.X (D.projection (G u).proj)).P ∧ (G u).proj.val.2 = u.2

theorem marked_off_low (hi : a.1 ∈ A.U) (hr : A.g a.1 ∉ lowTuples n k)
    (hc : ContinuousAt G a) (hu : ∀ᶠ t in 𝓝 a, Above A s G t) :
    MarkedSource 0 E.moving.variation.label (form (E := E)) (L.frame m ∘ G) a := by
  obtain ⟨y,R,g,z,θ,he,_⟩ := L.frame_records m (G a)
  have hh := hu.self_of_nhds
  unfold Above at hh
  rw [← he] at hh
  have hz : (a.1,z.val) = a := Prod.ext rfl hh.2
  obtain ⟨K,hs,hg⟩ := exists_generating_loops (D.X y).P (D.X y).w
  obtain ⟨M,hM,ρ,hρ,ht⟩ := horizontal_off_low A (m.2.1 y) hi hh.1 hr R.full hs θ
  rw [hz,R.repr.2.1] at hM
  rw [R.repr.2.1] at ht
  have hN := R.near_endpoint L m g θ hs hg hρ (univ_mem (f := 𝓝 y))
  rw [he] at hN
  have hv : ∀ᶠ t in 𝓝 a, ∀ p, (L.act g⁻¹).mulVec '' step E.moving.variation.label (M t) p =
      step E.moving.variation.label (L.frame m (G t)) p := by
    filter_upwards [hc.eventually hN,hu,(continuous_fst.tendsto a).eventually ht] with t hn hu ht p
    obtain ⟨b,S,f,c,w,δ,η,_,hf,hδ,hη,h'e⟩ := hn
    unfold Above at hu
    rw [← h'e] at hu ⊢
    have hd : (t.1,w.val) = t := Prod.ext rfl hu.2
    have hf' := ht (D.X b).P hu.1 S.W _ _ f hf S.full δ hδ w η hη p
    rw [hd] at hf'
    rw [L.frame_step,hf']
  refine ⟨L.frame_polarized m _,?_⟩
  intro d f hf he
  rw [← he] at hM hv
  obtain ⟨h₁,h₂,h₃⟩ := hM.self_of_nhds
  have hF := TotalFamily.horizontalFrame_of_velocity hf h₁ h₂.1 h₃
    (C := M ∘ f) (.of_forall fun _ _ => rfl)
  exact ⟨_,hF.of_change (L.act g⁻¹) (L.act_det g⁻¹) (hf.continuousAt.eventually hv)⟩

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
