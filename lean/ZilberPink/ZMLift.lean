import ZilberPink.ZMHalfplane
import ZilberPink.YXGroup

/-!
# Lifting the exponential parameter

A peripheral label determines which deck map acts
when the parameter translates by one period. The
same lifted map works at every integral period.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Set unitInterval
open scoped Topology

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω}
    {p : ℂ} {r k : ℝ} {q : Ω} {a : F}

structure ParameterLift (X : FlatCover F Ω) (p : ℂ) (r k : ℝ) (a : F) where
  L : ℂ → Ω
  cont : ContinuousOn L upper
  coord : ∀ z ∈ upper, X.z (L z) = param p r k z
  shift : ∀ z ∈ upper, L (z + (stride k : ℂ)) = X.deck a (L z)

theorem exists_lift (hk : k ≠ 0) (hm : MapsTo (param p r k) upper X.base)
    (ha : PeripheralLoop X p r a) : Nonempty (ParameterLift X p r k a) := by
  classical
  obtain ⟨q,γ,hγ⟩ := ha
  haveI := isOpen_upper.locPathConnectedSpace
  haveI := simple_upper.simplyConnectedSpace
  have hc : Continuous (param p r k) := continuous_iff_continuousAt.mpr fun z => (analytic p r k z).continuousAt
  let f : C(upper,X.base) := ⟨fun z => ⟨param p r k z,hm z.property⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  have he : X.proj q = f ⟨Complex.I,mem_upper⟩ := by
    apply Subtype.ext
    change X.z q = param p r k Complex.I
    have h := hγ 0
    rw [γ.source] at h
    simpa [around,param] using h
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := X.cover.existsUnique_continuousMap_lifts f _ q he
  let L := fun z => if h : z ∈ upper then g ⟨z,h⟩ else q
  have hL : ContinuousOn L upper := by
    rw [continuousOn_iff_continuous_restrict]
    have hh : upper.restrict L = g := by funext z; exact dif_pos z.property
    rw [hh]; exact g.continuous
  have h₀ : L Complex.I = q := (dif_pos mem_upper).trans hg
  have hP (z : ℂ) (hz : z ∈ upper) : X.z (L z) = param p r k z := by
    rw [show L z = g ⟨z,hz⟩ from dif_pos hz]
    exact congrArg Subtype.val (congrFun hg' ⟨z,hz⟩)
  let line := fun t : I => Complex.I + ((t.val * stride k : ℝ) : ℂ)
  have hl : Continuous line := by unfold line; fun_prop
  have hl' (t) : line t ∈ upper := shift_upper mem_upper _
  have hline : L ∘ line = γ := by
    refine X.cover.eq_of_comp_eq (hL.comp_continuous hl hl') γ.continuous (funext fun t => ?_) 0 ?_
    · exact Subtype.ext ((hP _ (hl' t)).trans ((param_circle p hk t.val).trans (hγ t).symm))
    simpa [line] using h₀
  have h₁ : L (Complex.I + (stride k : ℂ)) = X.deck a (L Complex.I) := by
    simpa [line,h₀] using congrFun hline 1
  refine ⟨⟨L,hL,hP,?_⟩⟩
  have hT : ContinuousOn (fun z => L (z + (stride k : ℂ))) upper :=
    hL.comp (continuous_id.add continuous_const).continuousOn (fun _ hz => shift_upper hz _)
  refine X.cover.eqOn_of_comp_eqOn simple_upper.isPathConnected.isConnected.isPreconnected
    hT ((X.continuous a).comp_continuousOn hL) ?_ mem_upper h₁
  intro z hz
  change X.proj (L (z + (stride k : ℂ))) = X.proj (X.deck a (L z))
  rw [X.preserves]
  exact Subtype.ext ((hP _ (shift_upper hz _)).trans ((param_stride p hk z).trans (hP z hz).symm))

variable [Group F] (L : ParameterLift X p r k a) (hd : RightDeck X)

include hd

theorem ParameterLift.period (n : ℕ) :
    L.L (Complex.I + ((n * stride k : ℝ) : ℂ)) = X.deck (a^n) (L.L Complex.I) := by
  induction n with
  | zero => simp [hd.one]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,← add_assoc,L.shift _ (shift_upper mem_upper _),
      ih,pow_succ,hd.mul]

end ZilberPink.Energy.Hermitian.EndCover
