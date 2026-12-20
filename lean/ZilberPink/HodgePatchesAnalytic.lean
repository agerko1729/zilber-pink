import ZilberPink.HodgePatchesBaire
import ZilberPink.AdherencePropagation

/-!
# Propagation from an analytic marked germ without an assumed arithmetic leaf
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

open ComplexGerms

theorem attached_closure (R : AttachedChart A u K) (hy : y ∈ parameterClosure u)
    (h : ∀ᶠ z in 𝓝 (R.g 0), z ∈ A → z ∈ parameterClosure y) :
    parameterClosure y = parameterClosure u := by
  refine Set.Subset.antisymm (fun _ hz p hp he => hz p hp (hy p hp he)) ?_
  intro z hz p hp he
  apply hz p hp
  let B := {t : Vec q | p.eval t = 0}
  have ha (t : Vec q) : ZerosAt B t :=
    ZerosAt.zero (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p)
  apply R.attached B (fun t _ => ha t)
  filter_upwards [R.analytic.continuousAt.eventually h,R.lands] with t ht hl
  exact ht hl.1.1 p hp he

theorem Covered.analytic (h : Covered A A) (hu : u ∈ A) (hA : A ⊆ parameterClosure u)
    (ha : ZerosAt A u) (hi : SliceIsolation A) :
    ∃ᶠ z in 𝓝 u, z ∈ A ∧ (∀ i, IsAlgebraic ℚ (z i)) ∧
      ∃ᶠ y in 𝓝 z, y ∈ A ∧ Separation.SeparatedOn (parameterClosure u) y := by
  obtain ⟨U,hU,hc,hcov⟩ := h
  haveI : Countable U := hU.to_subtype
  intro hn
  obtain ⟨W,hw,ho,hu'⟩ := mem_nhds_iff.mp hn
  obtain ⟨L⟩ := ha.exists_attachedChart hu (ho.mem_nhds hu')
  have hs : ∀ᶠ t in 𝓝 0, ∃ K : U, L.g t ∈ K.val := by
    filter_upwards [L.lands] with t ht
    obtain ⟨K,hK,he⟩ := hcov ht.1.1
    exact ⟨⟨K,hK⟩,he⟩
  obtain ⟨R,K,hK⟩ := L.exists_piece (fun K : U => K.val) (fun K => (hc _ K.property).compact.isClosed) hs
  have hp := hc _ K.property
  obtain ⟨v,hv,he,ht⟩ := hp.transfer
  have hv' := attached_closure R (hA hv) (hK.mono fun _ hh ha => he (hh ha))
  have hh := R.lands.self_of_nhds.1
  obtain ⟨z,⟨hz,hal⟩,hz'⟩ := ((hp.arithmetic hi hh.1 hK).and_eventually (ho.mem_nhds hh.2)).exists
  exact hw hz' ⟨hp.inside hz,hal,hv' ▸ ht z hz hal⟩

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
