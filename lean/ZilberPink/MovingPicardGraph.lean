import ZilberPink.MovingPicardGerm

/-!
# Passing from an arithmetic germ to the bounded comparison graph
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b} {T : V.WindowMarking x W} {h : ℝ}

namespace WindowGerm

variable (L : WindowGerm T) (hb : M.BaseSamples I u h j Z b)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i)) (hk : h < κ) (hg : κ < g)
    {s : ℝ} (hs : g < s)

def extension : ℕ → Vec W.dim → Vec L.m := (L.D.exists_extension hb hu hm hk hg L.solves).choose

omit [IrreducibleSpace X] in
theorem solves_extension :
    (∀ᶠ a in (I : Filter ℕ), L.extension hb hu hm hk hg a =ᶠ[𝓝 (W.center a)] L.G a) ∧
      (L.D.shrink hu.2 (hu.1.trans_lt hk) hg).Solves (L.extension hb hu hm hk hg) :=
  (L.D.exists_extension hb hu hm hk hg L.solves).choose_spec

def graph : V.WindowGraph ((W.shrink hu.2 (hu.1.trans_lt hk) hg).shrink hu.2 ((hu.1.trans_lt hk).trans hg) hs) := by
  let F := L.extension hb hu hm hk hg
  have hF := L.solves_extension hb hu hm hk hg
  refine V.linearWindow (e := L.e) hb hu hm (hk.trans hg) hs (L.D.shrink hu.2 (hu.1.trans_lt hk) hg)
    L.idx L.S F hF.2 ?_ ?_
  · exact (L.agreement hb hu hm hk hg hF.1 hF.2).mono fun _ h t ht => (h _ ht).1
  filter_upwards [L.size,hF.1] with a ha he
  change ‖L.extension hb hu hm hk hg a (W.center a)‖ ≤ _
  rw [he.self_of_nhds]
  exact ha

omit [IrreducibleSpace X] in
theorem agrees_graph :
    (L.graph hb hu hm hk hg hs).Agrees
      ((T.shrink hu.2 (hu.1.trans_lt hk) hg).shrink hu.2 ((hu.1.trans_lt hk).trans hg) hs) := by
  let T' := T.shrink hu.2 (hu.1.trans_lt hk) hg
  have hF := L.solves_extension hb hu hm hk hg
  have ha := L.agreement hb hu hm hk hg hF.1 hF.2
  filter_upwards [ha,T'.inner hu.2 ((hu.1.trans_lt hk).trans hg) hs] with a ha ht t h _
  exact (ha _ (ht t h).1).2

end WindowGerm
end
end ZilberPink.Coordinates.Variation
