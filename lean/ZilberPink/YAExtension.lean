import ZilberPink.YAStabilizer

/-!
# Continuous extension on the tuple stabilizer

We use product coordinates on the semidirect product. All values on
the stabilizer come from the finitely many basis words.
-/

namespace ZilberPink.Trace.Markings
open Filter Topology Matrix
noncomputable section

variable {W F H D T Γ G : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ] [Group G]
  [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
  (p : G →* M.kernel) (x : M.State) (m : ℕ)

def acting : M.stabilizer p x m →* MulAut F :=
  M.α.comp (M.kernel.subtype.comp (p.comp (M.stabilizer p x m).subtype))

theorem continuous_level : Continuous (M.level m x).P :=
  x.continuous.matrix_map (continuous_red m)

theorem continuous_level_change {B : Type*} [TopologicalSpace B] (v : B → M.kernel)
    (h : ∀ a, Continuous (fun b => M.subst (v b) (M.ι (M.w a)))) :
    Continuous (fun b => (reduceUnit (red m) (M.change (v b) x) : Matrix D D (ZMod (2^m)))) := by
  simp_rw [M.level_change]
  apply continuous_matrix
  intro i j
  have hs : Continuous (fun b => ∑ a, red m (M.b j a) •
      (M.level m x).P (M.subst (v b) (M.ι (M.w a)))) :=
    continuous_finsetSum _ (fun a _ => continuous_const.smul ((M.continuous_level x m).comp (h a)))
  exact hs.matrix_elem i M.e

theorem isOpen_stabilizer [Finite H] [TopologicalSpace G]
    (h : ∀ a : W, Continuous (fun g => M.subst (p g) (M.ι a))) :
    IsOpen (M.stabilizer p x m : Set G) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have hc := M.continuous_level_change x m p (fun a => h (M.w a))
  have hc' : ∀ᶠ k in 𝓝 g, reduceUnit (red m) (M.change (p k) x) =
      reduceUnit (red m) (M.change (p g) x) := by
    filter_upwards [hc.continuousAt ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _))]
      with k hk
    exact Units.ext hk
  have ha (i : H) : ∀ᶠ k in 𝓝 g, (M.level m x).P (M.subst (p k) (M.ι (M.u i))) =
      (M.level m x).P (M.subst (p g) (M.ι (M.u i))) := by
    exact ((M.continuous_level x m).comp (h (M.u i))).continuousAt
      ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _))
  filter_upwards [hc', eventually_all.mpr ha] with k hk ht
  change M.level m (p k • x) = M.level m x
  refine Eq.trans ?_ hg
  apply M.level_eq_iff.mpr
  constructor
  · intro i
    change (M.level m (p k • x)).row i = (M.level m (p g • x)).row i
    rw [M.level_smul, M.level_smul, hk]
    rfl
  · intro i
    change (M.level m (p k • x)).P (M.ι (M.u i)) = (M.level m (p g • x)).P (M.ι (M.u i))
    rw [M.level_smul, M.level_smul, hk]
    exact congrArg (fun B => (↑(reduceUnit (red m) (M.change (p g) x))⁻¹ : Matrix D D (ZMod (2^m))) *
      B * (reduceUnit (red m) (M.change (p g) x) : Matrix D D (ZMod (2^m)))) (ht i)

theorem continuous_extension [TopologicalSpace G]
    (h : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a))) :
    ∃ L : SemidirectProduct F (M.stabilizer p x m) (M.acting p x m) →* Matrix D D (ZMod (2^m)),
      (∀ a, L (SemidirectProduct.inl a) = (M.level m x).P a) ∧
      (∀ g, FixesColumn M.e (L (SemidirectProduct.inr g)) ∧
        (M.level m x).row ᵥ* L (SemidirectProduct.inr g) = (M.level m x).row) ∧
      Continuous (fun t : F × M.stabilizer p x m =>
        L (SemidirectProduct.inl t.1 * SemidirectProduct.inr t.2)) := by
  let v := fun g : M.stabilizer p x m => p (g : G)⁻¹
  let C := fun g => reduceUnit (red m) (M.change (v g) x)
  have he (g : M.stabilizer p x m) : M.subst (v g) = (M.acting p x m g).toMonoidHom := by
    dsimp [v, subst, acting]
    simp
  have hc (g : M.stabilizer p x m) : FixesColumn M.e (C g : Matrix D D (ZMod (2^m))) :=
    reduce_fixes _ (M.fixes _ _)
  have hst (g : M.stabilizer p x m) :
      rebase (M.level m x) (M.acting p x m g).toMonoidHom (C g) = M.level m x := by
    rw [← he]
    exact (M.level_smul m (v g) x).symm.trans ((M.stabilizer p x m).inv_mem g.property)
  obtain ⟨L,h₁,h₂⟩ := stabilizer_extension (reduce_normalized (red m) x.normalized)
    (M.acting p x m) C hc hst
  refine ⟨L,h₁,fun g => (h₂ g).2,?_⟩
  have hv (a : T) : Continuous (fun g => M.subst (v g) (M.ι (M.w a))) := by
    simp_rw [he]
    exact (h (M.w a)).comp continuous_subtype_val
  have hC := M.continuous_level_change x m v hv
  have he' (g) := (h₂ g).1
  simp_rw [map_mul, h₁, he']
  exact ((M.continuous_level x m).comp continuous_fst).mul (hC.comp continuous_snd)

end
end ZilberPink.Trace.Markings
