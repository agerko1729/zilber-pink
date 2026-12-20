import ZilberPink.DiskGaugeAgreement

/-!
# Local horizontal isomorphisms continue to a common comparison disk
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

structure ComparisonDisk (A B : Data r) (S : Set ℂ) where
  U : ℂ → Mat r
  W : ℂ → Mat r
  isOpen : IsOpen S
  connected : IsPreconnected S
  source : ∀ z ∈ S, ∀ i, AnalyticAt ℂ (A i) z
  target : ∀ z ∈ S, ∀ i, AnalyticAt ℂ (B i) z
  left : ∀ z ∈ S, Fundamental (A none) U z
  right : ∀ z ∈ S, Fundamental (B none) W z

theorem exists_disk (ha : RationalInParameter P A) (hb : RationalInParameter P B) (hx : x ∉ P) :
    ∃ S, x ∈ S ∧ Nonempty (ComparisonDisk A B S) := by
  obtain ⟨U,_,hu⟩ := exists_fundamental (ha.analytic none hx)
  obtain ⟨W,_,hw⟩ := exists_fundamental (hb.analytic none hx)
  have hp : ∀ᶠ z in 𝓝 x, z ∉ P := P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (hp.and (hu.and hw))
  exact ⟨ball x R,mem_ball_self hR,⟨U,W,isOpen_ball,(convex_ball _ _).isPreconnected,
    fun _ hz i => ha.analytic i (h hz).1,fun _ hz i => hb.analytic i (h hz).1,
    fun _ hz => (h hz).2.1,fun _ hz => (h hz).2.2⟩⟩

namespace ComparisonDisk
variable (D : ComparisonDisk A B S)
include D

def symm : ComparisonDisk B A S := ⟨D.W,D.U,D.isOpen,D.connected,D.target,D.source,D.right,D.left⟩

theorem analytic (h : ∀ z ∈ S, Between (A none) (B none) F z) : AnalyticOnNhd ℂ F S := by
  have hh : DifferentiableOn ℂ F S := fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  exact fun _ hz => hh.analyticAt (D.isOpen.mem_nhds hz)

theorem continues (hx : x ∈ S) (h : ∀ᶠ z in 𝓝 x, Between (A none) (B none) F z) :
    ∃ U : ℂ → Mat r, F =ᶠ[𝓝 x] U ∧ ∀ z ∈ S, Between (A none) (B none) U z := by
  have hh := D.isOpen.eventually_mem hx
  exact ⟨_,connected_germ (hh.mono D.left) (hh.mono D.right) h,
    fun z hz => (D.left z hz).connects (D.right z hz) _⟩

theorem extend (hx : x ∈ S) (h : Germ a A B x M) :
    ∃ U W, U x = M ∧ ∀ z ∈ S, Along a A B U W z := by
  obtain ⟨F,G,hx',h⟩ := h
  obtain ⟨U,hu,hu'⟩ := D.continues hx (h.mono fun _ hw => hw.1)
  obtain ⟨W,hw,hw'⟩ := D.symm.continues hx (h.mono fun _ ht => ht.2.1)
  have ha : ∀ᶠ t in 𝓝 x, Agreement a A B t (U t) (W t) := by
    filter_upwards [hu,hw,h] with t h₁ h₂ h₃
    rw [← h₁,← h₂]
    exact h₃.2.2
  exact ⟨U,W,hu.self_of_nhds.symm.trans hx',fun z hz => ⟨hu' z hz,hw' z hz,
    continue_agreement D.connected hx D.source D.target (D.analytic hu') (D.symm.analytic hw') ha hz⟩⟩

end ComparisonDisk

end FilteredLine
end
end ZilberPink.Fuchsian
