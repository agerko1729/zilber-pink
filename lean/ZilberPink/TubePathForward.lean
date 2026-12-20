import ZilberPink.TubePathAll

/-!
# Continuing a marking along short parameter paths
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
variable (m : Persistent (E := E)) {K : Set (D.Loop y)}

include m in
theorem Arrival.forward (hs : K.Finite) (hg : Generates K) :
    ∃ U ∈ 𝓝 y, ∀ t : B, ∀ β : Path y t, range β ⊆ U →
      ∃ (S : Arrival (E := E) t) (f : D.Loop y → D.Loop t),
        S.arc = R.arc.trans (.mk (β.map D.mark.continuous)) ∧
        Transported R.W (D.X y).w K S.W (D.X t).w f := by
  let A := D.sheets (Mat E.s)
  refine ⟨_,D.exists_slide m.1 y K hs,?_⟩
  intro t β hβ
  have hp (u) : β u ∈ A.patch y := (hβ ⟨u,rfl⟩).choose
  obtain ⟨ht,e,he,he'⟩ := hβ ⟨1,β.target⟩
  let χ := A.tr y t ht R.χ
  let ξ : Path (⟨y,A.mem y⟩ : A.patch y) ⟨t,ht⟩ :=
    ⟨⟨fun u => ⟨β u,hp u⟩,β.continuous.subtype_mk _⟩,Subtype.ext β.source,Subtype.ext β.target⟩
  let δ : D.Across R.χ χ := (ξ.map (A.continuous_sectionAt y R.χ)).cast
    (congrArg (Sheets.Total.mk y) (A.self y R.χ).symm) rfl
  let α := R.α.trans δ
  obtain ⟨W,hW⟩ := m.arrival χ α
  let S : Arrival (E := E) t := ⟨χ,α,W,hW⟩
  refine ⟨S,e.onPath,?_,m.1 _ _,hW.1.trans R.repr.1.symm,hW.2.1.trans R.repr.2.1.symm,
    hW.2.2.1.trans R.repr.2.2.1.symm,hg.change e,fun γ hγ => ⟨he' γ hγ,?_⟩⟩
  · change D.key (R.α.trans δ) = _
    unfold key
    rw [Path.map_trans,Path.map_trans,mk_trans]
    rfl
  change W.loopMatrices _ _ _ = _
  rw [hW.2.2.2,R.repr.2.2.2,← e.loops_apply]
  change R.χ (((D.chart y).e t ht).loops.symm (e.loops _)) = _
  rw [he,MulEquiv.symm_apply_apply]

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
