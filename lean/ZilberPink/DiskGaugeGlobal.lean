import ZilberPink.DiskGaugeUnique
import ZilberPink.GaugeLineRealized

/-!
# From rigidity and a local germ to a regular filtered gauge
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

theorem Along.congr {U W : ℂ → Mat r} (h : Along a A B F G z)
    (hu : U =ᶠ[𝓝 z] F) (hw : W =ᶠ[𝓝 z] G) : Along a A B U W z := by
  unfold Along Between
  rw [hu.self_of_nhds,hw.self_of_nhds]
  exact ⟨h.1.congr_of_eventuallyEq hu,h.2.1.congr_of_eventuallyEq hw,h.2.2⟩

theorem glue_germs (h : ∀ z ∉ P, UniqueAt a A B z) : ∃ U W, ∀ z ∉ P, Along a A B U W z := by
  let U (t) := Classical.epsilon (Germ a A B t)
  let W (t) := (U t)⁻¹
  have hu (t) (ht : t ∉ P) : Germ a A B t (U t) := Classical.epsilon_spec (h t ht).exists
  refine ⟨U,W,fun z hz => ?_⟩
  obtain ⟨F,G,_,hf⟩ := hu z hz
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hf
  have he : U =ᶠ[𝓝 z] F := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz,ball_mem_nhds z hR] with t ht ht'
    exact (h t ht).unique (hu t ht) (along_germ isOpen_ball (fun _ hs => hr hs) ht')
  have he' : W =ᶠ[𝓝 z] G := by
    filter_upwards [he,hf] with t ht ht'
    change (U t)⁻¹ = G t
    rw [ht,Matrix.inv_eq_right_inv ht'.2.2.right]
  exact hf.self_of_nhds.congr he he'

theorem Iso.germ (h : Iso P a A B) (hx : x ∉ P) : ∃ M, Germ a A B x M := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  refine ⟨F x,F,G,rfl,?_⟩
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with t ht
  exact ⟨hf.horizontal t ht,hg.horizontal t ht,(he t ht).1,(he t ht).2,
    ⟨hf.filtered t ht,hf.preserves t ht⟩,hg.filtered t ht,hg.preserves t ht⟩

theorem rigid_local_iff (ha : RationalInParameter P A) (hb : RationalInParameter P B)
    (hla : LogarithmicEnds P (A none)) (hlb : LogarithmicEnds P (B none))
    (hx : x ∉ P) (hr : RigidAt a A x) : Iso P a A B ↔ ∃ M, Germ a A B x M := by
  refine ⟨fun h => h.germ hx,?_⟩
  rintro ⟨M,hM⟩
  have h : UniqueAt a A B x := ⟨M,hM,fun _ hk => hr.unique hk hM⟩
  obtain ⟨F,G,hg⟩ := glue_germs fun z hz => h.propagate ha hb hx hz
  have h₁ : Horizontal P (A none) (B none) F := fun z hz => (hg z hz).1
  have h₂ : Horizontal P (B none) (A none) G := fun z hz => (hg z hz).2.1
  exact ⟨F,G,⟨h₁.regular_of_logarithmicEnds hla hlb,h₁,fun z hz => (hg z hz).2.2.forward.1,
    fun z hz => (hg z hz).2.2.forward.2⟩,⟨h₂.regular_of_logarithmicEnds hlb hla,h₂,
    fun z hz => (hg z hz).2.2.backward.1,fun z hz => (hg z hz).2.2.backward.2⟩,
    fun z hz => ⟨(hg z hz).2.2.left,(hg z hz).2.2.right⟩⟩

end FilteredLine
end
end ZilberPink.Fuchsian
