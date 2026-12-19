import ZilberPink.YPUniversal

/-!
# Local sections and transition loops of the based path cover

At the reference point the preferred section selects the
constant path. The transition from one section to another
is locally constant on every overlap.
-/

namespace ZilberPink.PathCover

open Set Function Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] (z : X)

structure DeckSections where
  U : X → Set X
  openU : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  s : X → X → Total z
  proj : ∀ i x, (s i x).proj = x
  cont : ∀ i x, x ∈ U i → ContinuousAt (s i) x
  pointed : s z z = point z

theorem exists_deckSections [PathConnectedSpace X] (h : HasBasis X) : Nonempty (DeckSections z) := by
  classical
  let b := fun x => if x = z then point z else (proj_surjective (z := z) x).choose
  have hb (x : X) : (b x).proj = x := by
    by_cases hx : x = z
    · subst x
      simp only [b,if_true,point]
    simp only [b,if_neg hx]
    exact (proj_surjective (z := z) x).choose_spec
  have hs (i : X) : ∃ (U : Set X) (s : X → Total z), IsOpen U ∧ i ∈ U ∧
      (∀ x, (s x).proj = x) ∧ (∀ x ∈ U, ContinuousAt s x) ∧ s i = b i := by
    obtain ⟨e,he,hm⟩ := (isCoveringMap h z).isLocalHomeomorph (b i)
    have he' : e (b i) = i := (congrFun hm (b i)).symm.trans (hb i)
    have hi : i ∈ e.target := he' ▸ e.map_source he
    let s := fun x => if x ∈ e.target then e.symm x else b x
    refine ⟨e.target,s,e.open_target,hi,?_,?_,?_⟩
    · intro x
      by_cases hx : x ∈ e.target
      · simp only [s,if_pos hx]
        exact (congrFun hm _).trans (e.right_inv hx)
      simp only [s,if_neg hx,hb]
    · intro x hx
      have hh : s =ᶠ[𝓝 x] e.symm := by
        filter_upwards [e.open_target.mem_nhds hx] with y hy
        exact if_pos hy
      exact (e.symm.continuousAt hx).congr_of_eventuallyEq hh
    exact (if_pos hi).trans ((congrArg e.symm he'.symm).trans (e.left_inv he))
  choose U s hu hv hp hc he using hs
  exact ⟨⟨U,hu,hv,s,hp,hc,(he z).trans (if_pos rfl)⟩⟩

namespace DeckSections

variable {z} (D : DeckSections z)

def label (i : X) (p : Total z) : FundamentalGroup X z :=
  (deck_transitive (D.s i p.proj) p (D.proj i p.proj)).choose

theorem spec (i : X) (p : Total z) : deck (D.label i p) (D.s i p.proj) = p :=
  (deck_transitive (D.s i p.proj) p (D.proj i p.proj)).choose_spec

def transition (i j x : X) := D.label i (D.s j x)

theorem trans_spec (i j x : X) : deck (D.transition i j x) (D.s i x) = D.s j x := by
  simpa only [D.proj,transition] using D.spec i (D.s j x)

theorem id (i x : X) : D.transition i i x = 1 :=
  deck_injective (D.s i x) ((D.trans_spec i i x).trans (deck_one _).symm)

theorem trans_label (i j : X) (p : Total z) :
    D.transition i j p.proj * D.label j p = D.label i p := by
  apply deck_injective (D.s i p.proj)
  simp only [deck_mul,D.trans_spec,D.spec]

theorem cocycle (i j k x : X) : D.transition i j x * D.transition j k x = D.transition i k x := by
  simpa only [D.proj,transition] using D.trans_label i j (D.s k x)

theorem pointed_label (a : FundamentalGroup X z) : D.label z (deck a (point z)) = a := by
  apply deck_injective (point z)
  have he := D.spec z (deck a (point z))
  change deck (D.label z (deck a (point z))) (D.s z z) = _ at he
  rwa [D.pointed] at he

theorem near_label (h : HasBasis X) {i : X} {p : Total z} (hi : p.proj ∈ D.U i) :
    ∀ᶠ q in 𝓝 p, D.label i q = D.label i p := by
  let a := D.label i p
  have ht : Tendsto (fun t : Total z => deck a (D.s i t.proj)) (𝓝 p) (𝓝 p) := by
    have hc := (continuous_deck a).continuousAt.comp ((D.cont i _ hi).comp (continuous_proj.continuousAt (x := p)))
    simpa only [comp_apply,a,D.spec] using hc.tendsto
  obtain ⟨V,hv,hv'⟩ := isLocallyInjective_iff_nhds.mp (isCoveringMap h z).isLocalHomeomorph.isLocallyInjective p
  filter_upwards [hv,ht.eventually hv] with q hq hq'
  apply deck_injective (D.s i q.proj)
  exact (D.spec i q).trans (hv' hq hq' (D.proj _ _).symm)

theorem near_transition (h : HasBasis X) {i j x : X} (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    ∀ᶠ y in 𝓝 x, D.transition i j y = D.transition i j x :=
  (D.cont j x hj).eventually (D.near_label h (by rw [D.proj]; exact hi))

end DeckSections
end
end ZilberPink.PathCover
