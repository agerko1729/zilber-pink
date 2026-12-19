import ZilberPink.NGPotential
import ZilberPink.NGComplex

/-!
# The maximum over a finite monodromy orbit

Near a point the possible values come from finitely many
fixed vectors in its marking, and all of them occur.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {D : Pencil V.weight V.label} {z : X} {v : Vec r}

theorem exists_continuous_max_potential (hs : M.Smooth) (hD : D.Good)
    (hr : star v = v) (hn : v ≠ 0) (hv : V.FiniteMonodromyOrbit z v) :
    ∃ H : X → ℝ, Continuous (H ∘ M.value) ∧ ∀ x,
      IsGreatest (range fun γ : Path (M.point x) (M.point z) => V.transportPotential D γ v) (H x) := by
  classical
  letI := M.pathConnected_points
  let K := fun x => (V.finite_transported_vectors hv x).toFinset
  let B := fun x y b => D.potential (V.Q x) (V.H x y) b
  have hK (x : X) (γ : Path (M.point x) (M.point z)) : (V.transportChange γ).v.mulVec v ∈ K x :=
    (Set.Finite.mem_toFinset _).mpr ⟨γ, rfl⟩
  have hc (x : X) (b : Vec r) (hb : b ∈ K x) : ContinuousAt (fun t => B x (M.value t) b) (M.point x) := by
    obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hb
    exact V.continuousAt_markedPotential D hs hD x ((V.transportChange γ).real_mulVec_v hr)
      ((V.transportChange γ).mulVec_v_ne_zero hn)
  have he (x : X) : ∃ m, IsGreatest
      (range fun γ : Path (M.point x) (M.point z) => V.transportPotential D γ v) m := by
    obtain ⟨b, hb, hm⟩ := (K x).exists_max_image (B x x) ⟨_, hK x (PathConnectedSpace.somePath _ _)⟩
    obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hb
    refine ⟨_, ⟨γ, V.transportPotential_eq D γ v⟩, ?_⟩
    rintro _ ⟨η, rfl⟩
    exact (V.transportPotential_eq D η v).le.trans (hm _ (hK x η))
  choose H hH using he
  refine ⟨H, continuous_iff_continuousAt.mpr ?_, hH⟩
  intro t
  let x := M.value t
  change ContinuousAt (H ∘ M.value) (M.point x)
  have hp : ∀ᶠ t in 𝓝 (M.point x), M.value t ∈ V.connectedPatch x :=
    (M.eventually_point_iff x _).mpr (V.open_connectedPatch hs x x (V.mem_connectedPatch x))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨γ, hγ⟩ := (hH x).1
    have h₀ : a < B x x ((V.transportChange γ).v.mulVec v) :=
      (ha.trans_eq hγ.symm).trans_eq (V.transportPotential_eq D γ v)
    filter_upwards [hp, continuousAt_const.eventually_lt (hc x _ (hK x γ)) h₀] with t ht hd
    obtain ⟨η, he⟩ := V.realizes_potential D ht γ v
    exact (hd.trans_eq he.symm).trans_le ((hH _).2 ⟨η, rfl⟩)
  · intro a ha
    have hh : ∀ᶠ t in 𝓝 (M.point x), ∀ b ∈ K x, B x (M.value t) b < a := by
      apply (eventually_all_finset _).mpr
      intro b hb
      apply (hc x b hb).eventually_lt continuousAt_const
      obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hb
      exact ((V.transportPotential_eq D γ v).symm.le.trans ((hH x).2 ⟨γ, rfl⟩)).trans_lt ha
    filter_upwards [hp, hh] with t ht hd
    obtain ⟨η, hη⟩ := (hH (M.value t)).1
    obtain ⟨γ, he⟩ := V.potential_from_center D ht η v
    exact ((hη.symm.trans he).le).trans_lt (hd _ (hK x γ))

end ZilberPink.Coordinates.Variation
